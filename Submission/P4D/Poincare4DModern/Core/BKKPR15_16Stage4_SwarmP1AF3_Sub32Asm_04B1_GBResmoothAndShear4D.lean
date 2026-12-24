import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04A_GBOnePassPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Assembly — Module 04B1: One-Pass `GB` Re-Smoothing, Finite Hits & Distinct-`x` Shear
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B1_GBResmoothAndShear4D`)

Implements Steps 1–2 of the acyclic ONE-PASS simultaneous Stage-2 `GB` push-down engine:
1. `sub32Asm_transv_comp_diffeo`: right-composition of `IsManifoldTransverseAt 4` with a smooth
   diffeomorphism `ψ : SmoothEucDiffeo 2` preserves transversality verbatim.
2. `sub32Asm_base_hits_finite` & `sub32Asm_torus_hits_finite`: finiteness of transverse hits of a
   smooth disc `f` with `st.baseMap (A_base × {0})` and `st.torusMap j₂ (torusPunctured2D × {0})`
   via `Sub32Asm_04A.sub32Asm_transverse_local_pullback_4d` + `r2b_injOn_open_nhds_of_compact`.
3. `sub32Asm_gb_resmooth_and_shear`: given a finite family `st : Fin N_st → SmoothModelSurfaceStage4D`
   of pairwise-disjoint stages whose boundaries lie in `K_pre` and whose open bodies avoid
   `K_pre ∪ K_MB`, plus a `K_pre`-clear continuous disc `f₂` and clean collar-vs-`M_B` strip data:
   - extracts per-stage rim guards `η_rim a ∈ (0, 1/4]`,
   - runs `sub32Asm_collar_B_isolation` and ONE `03D1B` re-smoothing transverse to all `B_surf`,
     all `A_base a`, and all `torusPunctured2D` while avoiding all 1D seam circles,
   - proves finiteness of all interior `M_B` hits, all base hits, and all torus hits, and
   - applies ONE `R2B_05A.r2b_exists_distinct_x_shear_parabLens2D` to produce smooth `f_sh` with
     pairwise distinct `x`-coordinates across ALL hits `P_base ∪ P_tor ∪ P_MB_int`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Transversality Under Diffeomorphism & Finite Stage Core Hits -/

section TransvDiffeoAndFiniteHits

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Right-composition by a smooth diffeomorphism `ψ.toEquiv.symm` preserves `IsManifoldTransverseAt 4`. -/
lemma sub32Asm_transv_comp_diffeo
    {g f : Euc 2 → M} {x q : Euc 2} (ψ : SmoothEucDiffeo 2)
    (hf_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f (ψ.toEquiv.symm q))
    (htr : IsManifoldTransverseAt 4 g f x (ψ.toEquiv.symm q)) :
    IsManifoldTransverseAt 4 g (f ∘ ψ.toEquiv.symm) x q := by
  intro hmeet
  have hsp := htr hmeet
  let e := chartAt Euc4 (g x)
  have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hef_diff : DifferentiableAt ℝ (e ∘ f) (ψ.toEquiv.symm q) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_of_mem_maximalAtlas he_mem |>.contMDiffAt
        (e.open_source.mem_nhds ((show g x = f (ψ.toEquiv.symm q) from hmeet) ▸ mem_chart_source _ _))).comp _ hf_cd)).differentiableAt (by simp)
  have hinv_diff : DifferentiableAt ℝ (ψ.toEquiv.symm : Euc 2 → Euc 2) q :=
    ψ.contDiff_invFun.contDiffAt.differentiableAt (by simp)
  have hfwd_diff : DifferentiableAt ℝ (ψ.toEquiv : Euc 2 → Euc 2) (ψ.toEquiv.symm q) :=
    ψ.contDiff_toFun.contDiffAt.differentiableAt (by simp)
  have hcomp_id : (ψ.toEquiv : Euc 2 → Euc 2) ∘ (ψ.toEquiv.symm : Euc 2 → Euc 2) = id := by
    funext z; exact ψ.toEquiv.apply_symm_apply z
  have hcomp_id2 : (ψ.toEquiv.symm : Euc 2 → Euc 2) ∘ (ψ.toEquiv : Euc 2 → Euc 2) = id := by
    funext z; exact ψ.toEquiv.symm_apply_apply z
  have hfd_comp : fderiv ℝ (e ∘ (f ∘ ψ.toEquiv.symm)) q =
      (fderiv ℝ (e ∘ f) (ψ.toEquiv.symm q)).comp (fderiv ℝ (ψ.toEquiv.symm : Euc 2 → Euc 2) q) :=
    fderiv_comp q hef_diff hinv_diff
  have hsurj_inv : Function.Surjective (fderiv ℝ (ψ.toEquiv.symm : Euc 2 → Euc 2) q) := by
    intro v
    have hL : (fderiv ℝ (ψ.toEquiv.symm : Euc 2 → Euc 2) q).comp
        (fderiv ℝ (ψ.toEquiv : Euc 2 → Euc 2) (ψ.toEquiv.symm q)) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := fderiv_comp (ψ.toEquiv.symm q)
        (by simpa using hinv_diff : DifferentiableAt ℝ (ψ.toEquiv.symm : Euc 2 → Euc 2) (ψ.toEquiv (ψ.toEquiv.symm q)))
        hfwd_diff
      rw [ψ.toEquiv.apply_symm_apply, hcomp_id2, fderiv_id] at h1
      exact h1.symm
    exact ⟨fderiv ℝ (ψ.toEquiv : Euc 2 → Euc 2) (ψ.toEquiv.symm q) v, by
      have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hL
      simpa using this⟩
  have hrng : LinearMap.range (fderiv ℝ (e ∘ (f ∘ ψ.toEquiv.symm)) q).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ f) (ψ.toEquiv.symm q)).toLinearMap := by
    rw [hfd_comp]; ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨u, hu⟩ => ⟨_, hu⟩, fun ⟨v, hv⟩ => by obtain ⟨u, rfl⟩ := hsurj_inv v; exact ⟨u, hv⟩⟩
  change LinearMap.range (fderiv ℝ (e ∘ g) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ (f ∘ ψ.toEquiv.symm)) q).toLinearMap = ⊤
  rw [hrng]
  exact hsp

/-- Local zero-isolation of a `C^∞` map `b : Euc 2 → Euc 2` with `b 0 = 0` and bijective `fderiv ℝ b 0`. -/
private lemma sub32Asm_local_zero_isolated
    {b : Euc 2 → Euc 2} (hb0 : b 0 = 0) (hb_cd : ContDiffAt ℝ ∞ b 0)
    (hb_bij : Function.Bijective (fderiv ℝ b 0)) :
    ∃ r > 0, ∀ h ∈ Metric.ball (0 : Euc 2) r, b h = 0 → h = 0 := by
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ b 0).toLinearMap hb_bij).toContinuousLinearEquiv
  have hb_strict : HasStrictFDerivAt b (L : Euc 2 →L[ℝ] Euc 2) 0 :=
    (hb_cd.hasStrictFDerivAt_fderiv (by simp))
  let φ := hb_strict.toOpenPartialHomeomorph b
  have h0_src : (0 : Euc 2) ∈ φ.source := hb_strict.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp φ.open_source 0 h0_src
  exact ⟨r, hr0, fun h hh hbh => φ.injOn (hr_sub hh) h0_src (hbh.trans hb0.symm)⟩

/-- Finiteness of transverse hits of smooth `f` on `parabLens2D` with a compact base subset
`A_base ⊆ A_full` of `SmoothModelSurfaceStage4D`. -/
lemma sub32Asm_base_hits_finite
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {A_base : Set (Euc 2)} (hA_cpt : IsCompact A_base)
    (hA_sub_pb : ∀ u ∈ A_base,
      euc2ProdToEuc4 (u, 0) ∈ handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)
    {f : Euc 2 → M} {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hTr : ∀ p ∈ parabLens2D, ∀ x ∈ A_base, f p = st.baseMap (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u => st.baseMap (euc2ProdToEuc4 (u, 0))) f x p) :
    {p ∈ parabLens2D | ∃ x ∈ A_base, f p = st.baseMap (euc2ProdToEuc4 (x, 0))}.Finite := by
  let g := st.toThickened.genus
  have hgp := st.genus_pos
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    let A_full : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    have hEq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hgp := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
        exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
    rw [← hEq]
    have hAfull_cl : IsClosed A_full := by
      have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
          ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
      rw [this]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAfull_cl fun _ h =>
      mem_closedBall_zero_iff.mpr h.1).prod (isCompact_closedBall (0 : Euc 2) 1)).image
        euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_core : Set M := st.baseMap '' (euc2ProdToEuc4 '' (A_base ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))
  have hKcore_cpt : IsCompact K_core :=
    ((hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (st.contMDiffOn_baseMap.continuousOn.mono (by
        rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩; exact st.base_subset_dom (hA_sub_pb u hu)))
  let P_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A_base, f p = st.baseMap (euc2ProdToEuc4 (x, 0))}
  have hP_eq : P_hit = parabLens2D ∩ f ⁻¹' K_core := by
    ext p; constructor
    · rintro ⟨hp, x, hx, hfx⟩; exact ⟨hp, _, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, hfx.symm⟩
    · rintro ⟨hp, _, ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩, hfx⟩; exact ⟨hp, x, hx, hfx.symm⟩
  have hP_cpt : IsCompact P_hit := by
    rw [hP_eq]
    exact isCompact_parabLens2D.of_isClosed_subset
      ((hf_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed
        isCompact_parabLens2D.isClosed hKcore_cpt.isClosed)
      Set.inter_subset_left
  refine s32c_finite_of_compact_isolated hP_cpt fun p₀ ⟨hp₀, x₀, hx₀, hhit⟩ => ?_
  have hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ st.baseOpenDom := st.base_subset_dom (hA_sub_pb x₀ hx₀)
  obtain ⟨a_loc, b_loc, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hloc⟩ :=
    sub32Asm_transverse_local_pullback_4d st.isOpen_baseOpenDom hz₀_mem st.contMDiffOn_baseMap
      (st.bij_fderiv_baseMap _ hz₀_mem) hUf_open (hLens_Uf hp₀) hf_cd hhit (hTr p₀ hp₀ x₀ hx₀ hhit)
  obtain ⟨r_iso, hriso0, hiso⟩ := sub32Asm_local_zero_isolated hb0 hb_cd hb_bij
  have hpair_cont : ContinuousAt (fun h : Euc 2 => euc2ProdToEuc4 (a_loc h, b_loc h)) 0 :=
    euc2ProdToEuc4CLM.continuous.continuousAt.comp
      ((ha_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))).prodMk
        (hb_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))))
  have h0_th : euc2ProdToEuc4 (a_loc 0, b_loc 0) ∈ Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp) := by
    rw [ha0, hb0]; exact Metric.self_subset_thickening hrinj0 _ (hA_sub_pb x₀ hx₀)
  obtain ⟨r_th, hrth0, hrth⟩ := Metric.mem_nhds_iff.mp
    (hpair_cont.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds h0_th))
  let r_f : ℝ := min r_dom (min r_iso r_th)
  refine ⟨r_f, lt_min hrdom0 (lt_min hriso0 hrth0), fun q ⟨hqB, _, x, hx, hqhit⟩ => ?_⟩
  have hh_dom : q - p₀ ∈ Metric.ball (0 : Euc 2) r_dom := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hqB).trans_le (min_le_left _ _)
  have hh_iso : q - p₀ ∈ Metric.ball (0 : Euc 2) r_iso := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hqB).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_th : q - p₀ ∈ Metric.ball (0 : Euc 2) r_th := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hqB).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hfq := (hloc (q - p₀) hh_dom).2
  rw [add_sub_cancel] at hfq
  have hz_eq := hrinj (hrth hh_th) (Metric.self_subset_thickening hrinj0 _ (hA_sub_pb x hx))
    (hfq.trans hqhit)
  have hb_zero : b_loc (q - p₀) = 0 := by
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hz_eq
  exact sub_eq_zero.mp (hiso (q - p₀) hh_iso hb_zero)

/-- Finiteness of transverse hits of smooth `f` on `parabLens2D` with a punctured torus core
`st.torusMap j₂ (torusPunctured2D × {0})` of `SmoothModelSurfaceStage4D`. -/
lemma sub32Asm_torus_hits_finite
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus)
    {f : Euc 2 → M} {U_f : Set (Euc 2)} (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hTr : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f p = st.torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u : Euc 2 => st.torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) :
    {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D, f p = st.torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}.Finite := by
  obtain ⟨r_G, hrG0, _, hrG⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  let mk0 : BoundaryS1 × BoundaryS1 → Euc4 := fun q => torusThickMap q.1.1 q.2.1 0
  have hmk0_c : Continuous mk0 :=
    s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const)
  have hmk0_mod : ∀ q ∈ torusPunctured2D, mk0 q ∈ modelPuncturedTorus4D := fun q hq =>
    ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩
  let K_core : Set M := st.torusMap j₂ '' (mk0 '' torusPunctured2D)
  have hKcore_cpt : IsCompact K_core :=
    (v0_isCompact_torusPunctured2D.image hmk0_c).image_of_continuousOn
      ((st.contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨q, hq, hqe⟩ =>
        st.torus_subset_dom j₂ (hqe ▸ hmk0_mod q hq))
  let P_hit : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D, f p = st.torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}
  have hP_eq : P_hit = parabLens2D ∩ f ⁻¹' K_core := by
    ext p; constructor
    · rintro ⟨hp, q, hq, hfp⟩; exact ⟨hp, mk0 q, ⟨q, hq, rfl⟩, hfp.symm⟩
    · rintro ⟨hp, _, ⟨q, hq, rfl⟩, hfp⟩; exact ⟨hp, q, hq, hfp.symm⟩
  have hP_cpt : IsCompact P_hit := by
    rw [hP_eq]
    exact isCompact_parabLens2D.of_isClosed_subset
      ((hf_cd.continuousOn.mono hLens_Uf).preimage_isClosed_of_isClosed
        isCompact_parabLens2D.isClosed hKcore_cpt.isClosed)
      Set.inter_subset_left
  refine s32c_finite_of_compact_isolated hP_cpt fun p₀ ⟨hp₀, ⟨θ₀, φ₀⟩, hq₀, hhit⟩ => ?_
  let Ψ_loc : Euc4 → M := fun z => st.torusMap j₂ (r2bTorusLocalMap θ₀ φ₀ z)
  let U_loc : Set Euc4 := r2bTorusLocalMap θ₀ φ₀ ⁻¹' st.torusOpenDom j₂
  have hUloc_open : IsOpen U_loc :=
    (st.isOpen_torusOpenDom j₂).preimage (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous
  have hz₀_mem : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ U_loc := by
    change r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)) ∈ st.torusOpenDom j₂
    rw [r2bTorusLocalMap_zero_left]
    exact st.torus_subset_dom j₂ (hmk0_mod (θ₀, φ₀) hq₀)
  have hΨloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_loc U_loc :=
    (st.contMDiffOn_torusMap j₂).comp (contDiff_r2bTorusLocalMap θ₀ φ₀).contMDiff.contMDiffOn fun _ hz => hz
  have hΨloc_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_loc (euc2ProdToEuc4 (0, 0))) ∘ Ψ_loc)
      (euc2ProdToEuc4 (0, 0))) :=
    sub32Asm_torusLocal_bij_fderiv_zero (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂)
      (st.bij_fderiv_torusMap j₂) (st.torus_subset_dom j₂ (hmk0_mod (θ₀, φ₀) hq₀))
  have hhit' : f p₀ = Ψ_loc (euc2ProdToEuc4 (0, 0)) := by
    dsimp only [Ψ_loc]; rw [r2bTorusLocalMap_zero_left]; exact hhit
  obtain ⟨a_loc, b_loc, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hloc⟩ :=
    sub32Asm_transverse_local_pullback_4d hUloc_open hz₀_mem hΨloc_cd hΨloc_bij
      hUf_open (hLens_Uf hp₀) hf_cd hhit' (hTr p₀ hp₀ θ₀ φ₀ hq₀ hhit)
  obtain ⟨r_iso, hriso0, hiso⟩ := sub32Asm_local_zero_isolated hb0 hb_cd hb_bij
  have ha_at : ContinuousAt a_loc 0 := ha_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))
  have hb_at : ContinuousAt b_loc 0 := hb_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrdom0))
  have hmap_at : ContinuousAt (fun h : Euc 2 => r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a_loc h, b_loc h))) 0 :=
    (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous.continuousAt.comp
      (euc2ProdToEuc4CLM.continuous.continuousAt.comp (ha_at.prodMk hb_at))
  have h0_th : r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a_loc 0, b_loc 0)) ∈
      Metric.thickening r_G modelPuncturedTorus4D := by
    rw [ha0, hb0, r2bTorusLocalMap_zero_left]
    exact Metric.self_subset_thickening hrG0 _ (hmk0_mod (θ₀, φ₀) hq₀)
  obtain ⟨r_th, hrth0, hrth⟩ := Metric.mem_nhds_iff.mp
    (hmap_at.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds h0_th))
  obtain ⟨r_b1, hrb10, hrb1⟩ := Metric.mem_nhds_iff.mp
    (hb_at.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hb0]; exact Metric.mem_ball_self zero_lt_one)))
  let r_f : ℝ := min r_dom (min r_iso (min r_th r_b1))
  refine ⟨r_f, lt_min hrdom0 (lt_min hriso0 (lt_min hrth0 hrb10)), fun q ⟨hqB, _, ⟨θ, φ⟩, hq, hqhit⟩ => ?_⟩
  have hdist : dist q p₀ < r_f := Metric.mem_ball.mp hqB
  have hh_dom : q - p₀ ∈ Metric.ball (0 : Euc 2) r_dom := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]; exact hdist.trans_le (min_le_left _ _)
  have hh_iso : q - p₀ ∈ Metric.ball (0 : Euc 2) r_iso := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_th : q - p₀ ∈ Metric.ball (0 : Euc 2) r_th := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_b1 : q - p₀ ∈ Metric.ball (0 : Euc 2) r_b1 := by
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    exact hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hfq := (hloc (q - p₀) hh_dom).2
  rw [add_sub_cancel] at hfq
  have hz_eq := hrG (hrth hh_th) (Metric.self_subset_thickening hrG0 _ (hmk0_mod (θ, φ) hq))
    (hfq.trans hqhit)
  have hb_lt1 : ‖b_loc (q - p₀)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hrb1 hh_b1
  have hb_gt4 : ∀ i : Fin 2, -4 < (b_loc (q - p₀)) i := fun i => by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (b_loc (q - p₀)) i).trans_lt hb_lt1
    linarith [(abs_lt.mp h1).1]
  have hloc_eq : r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a_loc (q - p₀), b_loc (q - p₀))) =
      torusThickMap (s32cRotS1 ((a_loc (q - p₀)) 0) θ₀).1 (s32cRotS1 ((a_loc (q - p₀)) 1) φ₀).1
        (b_loc (q - p₀)) := by
    unfold r2bTorusLocalMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  dsimp only [mk0] at hz_eq
  rw [hloc_eq] at hz_eq
  have hu1 := r2bTorusUnpack_torusThickMap
    (θ := s32cRotS1 ((a_loc (q - p₀)) 0) θ₀) (φ := s32cRotS1 ((a_loc (q - p₀)) 1) φ₀)
    (v := b_loc (q - p₀)) (hb_gt4 0) (hb_gt4 1)
  have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := (0 : Euc 2)) (by norm_num) (by norm_num)
  have hb_zero : b_loc (q - p₀) = 0 :=
    hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hz_eq).trans hu2.2.1)
  exact sub_eq_zero.mp (hiso (q - p₀) hh_iso hb_zero)

end TransvDiffeoAndFiniteHits

/-! ## Section 2: One-Pass `GB` Re-Smoothing & Distinct-`x` Shear Driver -/

section GBResmoothAndShear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Steps 1–2 of the One-Pass Simultaneous `GB` Engine (`sub32Asm_gb_resmooth_and_shear`)**:
Given a finite family of pairwise-disjoint `SmoothModelSurfaceStage4D` stages whose boundaries lie
in closed `K_pre`, a continuous `K_pre`-clear disc `f₂` inside the `(c, L)`-shell, and clean
collar-vs-`M_B` strip data, executes ONE `03D1B` re-smoothing and ONE `R2B_05A` distinct-`x` shear
to produce smooth `f_sh` on `U_f ⊇ parabLens2D` with:
- per-stage rim guards `η_rim a ∈ (0, 1/4]` avoided by `f_sh '' parabLens2D`,
- finite transverse interior base hit sets `P_base a ⊆ parabLensInt2D` (every hit in `interior (A_base a)`),
- finite transverse interior torus hit sets `P_tor a j₂ ⊆ parabLensInt2D` (every hit with `Q > 1/16`),
- finite interior `K_MB` hit set `P_MB_int ⊆ parabLensInt2D` and top-parabola `K_MB` avoidance, and
- pairwise distinct `x`-coordinates across the ENTIRE union `P_base ∪ P_tor ∪ P_MB_int`! -/
theorem sub32Asm_gb_resmooth_and_shear
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_pre K_MB : Set M} (hKpre_cl : IsClosed K_pre)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj_pre : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_pre)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2} {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hKMB_cov : ∀ y ∈ K_MB, dist (r p₀) (r y) < c * η_r2W (r p₀) →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k u = y)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k : Fin N_B, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
        B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
          k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k : Fin N_B, ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, ∀ s : ℝ, |s| < 1 →
      B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N_st : ℕ} {K_st : Fin N_st → Set M} {b_st : ∀ a : Fin N_st, FramedDiskBoundary M (K_st a)}
    (st : ∀ a : Fin N_st, SmoothModelSurfaceStage4D (b_st a))
    (hBdry_sub_pre : ∀ a : Fin N_st, Set.range (b_st a).map ⊆ K_pre)
    (hΦ_disj_st : ∀ a : Fin N_st,
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (st a).toThickened.thickening)
    {f₂ : Euc 2 → M}
    (hf₂_cont : ContinuousOn f₂ parabLens2D)
    (hf₂_bdry : ∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj_pre : Disjoint (f₂ '' parabLens2D) K_pre)
    (hf₂_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f₂ p)) < c * η_r2W (r p₀)) :
    ∃ (η_rim : Fin N_st → ℝ) (U_f : Set (Euc 2)) (f_sh : Euc 2 → M),
      (∀ a, 0 < η_rim a ∧ η_rim a ≤ 1 / 4) ∧
      IsOpen U_f ∧ parabLens2D ⊆ U_f ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f ∧
      (∀ p ∈ parabLensBdry2D, f_sh p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_sh '' parabLens2D) K_pre ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_sh p)) < c * η_r2W (r p₀)) ∧
      (∀ a : Fin N_st, Disjoint (f_sh '' parabLens2D)
        ((st a).baseMap '' (euc2ProdToEuc4 ''
          ({u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2)))) ∧
      let A_base (a : Fin N_st) : Set (Euc 2) :=
        {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2 ∧
          ∀ j₂ : Fin (st a).toThickened.genus,
            punctureRadius (st a).toThickened.genus ≤
              ‖u - punctureCenter (st a).toThickened.genus j₂‖}
      let P_base (a : Fin N_st) : Set (Euc 2) :=
        {p ∈ parabLens2D | ∃ x ∈ A_base a, f_sh p = (st a).baseMap (euc2ProdToEuc4 (x, 0))}
      let P_tor (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Set (Euc 2) :=
        {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D,
          f_sh p = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}
      let P_MB_int : Set (Euc 2) := {p ∈ parabLensInt2D | f_sh p ∈ K_MB}
      (∀ a, (P_base a).Finite ∧ P_base a ⊆ parabLensInt2D) ∧
      (∀ a, ∀ p ∈ parabLens2D, ∀ x ∈ A_base a, f_sh p = (st a).baseMap (euc2ProdToEuc4 (x, 0)) →
        x ∈ interior (A_base a) ∧
        ‖x‖ < 1 - η_rim a / 2 ∧
        (∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus < ‖x - punctureCenter (st a).toThickened.genus j₂‖) ∧
        IsManifoldTransverseAt 4 (fun u => (st a).baseMap (euc2ProdToEuc4 (u, 0))) f_sh x p) ∧
      (∀ a j₂, (P_tor a j₂).Finite ∧ P_tor a j₂ ⊆ parabLensInt2D) ∧
      (∀ a j₂, ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
        f_sh p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) →
        (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ∧
        IsManifoldTransverseAt 4
          (fun u => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f_sh 0 p) ∧
      P_MB_int.Finite ∧
      (∀ p ∈ parabLens2D, |p 0| < 1 → p 1 = 1 - p 0 ^ 2 → f_sh p ∉ K_MB) ∧
      Set.InjOn (fun p : Euc 2 => p 0) ((⋃ a, P_base a) ∪ (⋃ a, ⋃ j₂, P_tor a j₂) ∪ P_MB_int) := by
  classical
  have hf₂_cpt : IsCompact (f₂ '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf₂_cont
  -- Step 1A: Per-stage rim guard `η_rim a ∈ (0, 1/4]` and margin `δ_g a > 0`:
  have hRim_each : ∀ a : Fin N_st, ∃ η_r δ_g : ℝ,
      0 < η_r ∧ η_r ≤ 1 / 4 ∧ 0 < δ_g ∧
      ∀ y ∈ f₂ '' parabLens2D,
        ∀ z ∈ (st a).baseMap '' (euc2ProdToEuc4 ''
          ({u : Euc 2 | 1 - η_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2)),
          δ_g ≤ dist y z := by
    intro a
    let g := (st a).toThickened.genus
    have hgp := (st a).genus_pos
    let S_bdy : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2)
    have hSbdy_cpt : IsCompact S_bdy :=
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hSbdy_sub : S_bdy ⊆ (st a).baseOpenDom ∩ (st a).baseMap ⁻¹' (f₂ '' parabLens2D)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let q : attachingRegion := ⟨(⟨u, Metric.sphere_subset_closedBall hu⟩, ⟨v, hv⟩), hu⟩
      have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase hgp (p := q.1)
        (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
      refine ⟨(st a).base_subset_dom ⟨q.1, hq_pb, rfl⟩, fun hm => ?_⟩
      exact Set.disjoint_left.mp hf₂_disj_pre hm (hBdry_sub_pre a ⟨q, ((st a).agrees_b q).symm⟩)
    obtain ⟨r_rim, hrrim0, hrrim_sub⟩ := hSbdy_cpt.exists_thickening_subset_open
      ((st a).contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage (st a).isOpen_baseOpenDom
        hf₂_cpt.isClosed.isOpen_compl) hSbdy_sub
    let η_r : ℝ := min (1 / 4 : ℝ) (r_rim / 2)
    have hηr0 : 0 < η_r := lt_min (by norm_num) (half_pos hrrim0)
    have hηr_le : η_r ≤ 1 / 4 := min_le_left _ _
    let B_g : Set (Euc 2) := {u : Euc 2 | 1 - η_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    have hBg_cpt : IsCompact B_g :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ h => mem_closedBall_zero_iff.mpr h.2
    have hBg_disj : Disjoint (f₂ '' parabLens2D) ((st a).baseMap '' (euc2ProdToEuc4 '' (B_g ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hu_pos : 0 < ‖u‖ := by linarith [hu.1, hηr_le]
      let u1 : Euc 2 := ‖u‖⁻¹ • u
      have hu1_s : u1 ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) < r_rim := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u1, v) = euc2ProdToEuc4 (u - u1, 0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u - u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have heq : u - u1 = (‖u‖ - 1) • u1 := by
          dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
        have hnu : ‖u - u1‖ = 1 - ‖u‖ := by
          rw [heq, norm_smul, mem_sphere_zero_iff_norm.mp hu1_s, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hu.2])]; ring
        have hne : ‖euc2ProdToEuc4 (u - u1, 0)‖ = 1 - ‖u‖ := by
          rw [← hnu]; nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u1, 0)), norm_nonneg (u - u1)]
        rw [hne]; linarith [hu.1, min_le_right (1 / 4 : ℝ) (r_rim / 2)]
      exact (hrrim_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u1, v), ⟨hu1_s, hv⟩, rfl⟩, hdist⟩)).2 hy
    have hKg_cpt : IsCompact ((st a).baseMap '' (euc2ProdToEuc4 '' (B_g ×ˢ ClosedD2))) :=
      ((hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        ((st a).contMDiffOn_baseMap.continuousOn.mono fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, hpe⟩ => by
          rw [← hpe]
          refine (st a).base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.2⟩, ⟨v, hv⟩), fun j₂ => ?_, rfl⟩
          by_contra hlt; push Not at hlt
          linarith [punctureBall_norm_lt_quarter hgp j₂ hlt.le, hu.1, hηr_le])
    obtain ⟨δ_g, hδg0, hδg⟩ := bdyV2_exists_pos_dist_compact_closed hf₂_cpt hKg_cpt.isClosed hBg_disj
    exact ⟨η_r, δ_g, hηr0, hηr_le, hδg0, hδg⟩
  choose η_rim δ_g hηr0 hηr_le hδg0 hδg using hRim_each
  let δ_C0 : ℝ :=
    (insert (1 : ℝ) (Finset.univ.image (fun a : Fin N_st => δ_g a / 2))).min' (Finset.insert_nonempty _ _)
  have hδC0_pos : 0 < δ_C0 := by
    dsimp only [δ_C0]; rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hx' with ⟨a, _, rfl⟩; exact half_pos (hδg0 a)
  have hδC0_le : ∀ a : Fin N_st, δ_C0 ≤ δ_g a / 2 := fun a =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
  -- Step 1B: Define `A_base a`, build smooth global disc covers for all `A_base a` & all `torusPunctured2D`:
  let A_base (a : Fin N_st) : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2 ∧
      ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖}
  have hAbase_sub_pb : ∀ a u, u ∈ A_base a →
      euc2ProdToEuc4 (u, 0) ∈ handleToEuc4 '' puncturedDiscBase (st a).toThickened.genus (st a).genus_pos :=
    fun a u hu => ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu.1, hηr0 a])⟩,
      ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), hu.2, rfl⟩
  have hAbase_cpt : ∀ a, IsCompact (A_base a) := fun a => by
    have hcl : IsClosed (A_base a) := by
      have : A_base a = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim a / 2} ∩
          ⋂ j₂ : Fin (st a).toThickened.genus,
            {u : Euc 2 | punctureRadius (st a).toThickened.genus ≤
              ‖u - punctureCenter (st a).toThickened.genus j₂‖} := by ext; simp [A_base]
      rw [this]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ hu =>
      mem_closedBall_zero_iff.mpr (by linarith [hu.1, hηr0 a])
  have hBaseCov : ∀ a : Fin N_st, ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
      (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b)) ∧
      (∀ (f : Euc 2 → M) (p : Euc 2),
        (∀ b : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf b) p u) →
        ∀ x ∈ A_base a, IsManifoldTransverseAt 4 (fun u => (st a).baseMap (euc2ProdToEuc4 (u, 0))) f x p) := by
    intro a
    let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' (st a).baseOpenDom
    have hUg_open : IsOpen U_g :=
      (st a).isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    exact r2b_chart_local_transv_cover hUg_open (hAbase_cpt a)
      (fun u hu => (st a).base_subset_dom (hAbase_sub_pb a u hu))
      ((st a).contMDiffOn_baseMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
        fun _ hu => hu)
  choose B_base surf_base hsb_cd hsb_tr using hBaseCov
  have hTorCov : ∀ (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus),
      ∃ (B : ℕ) (surf : Fin B → Euc 2 → M),
        (∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b)) ∧
        (∀ (f : Euc 2 → M) (p : Euc 2),
          (∀ b : Fin B, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 f (surf b) p u) →
          ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
            IsManifoldTransverseAt 4
              (fun u => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) f 0 p) := fun a j₂ =>
    r2b_torus_local_transv_cover ((st a).isOpen_torusOpenDom j₂) ((st a).contMDiffOn_torusMap j₂)
      v0_isCompact_torusPunctured2D
      (fun q hq => (st a).torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩)
  choose B_tor surf_tor hst_cd hst_tr using hTorCov
  -- Pack all 2D surfaces & all 1D seam curves into single finite `Fin` families:
  let I_surf := Fin N_B ⊕ (Σ a : Fin N_st, Fin (B_base a)) ⊕
    (Σ a : Fin N_st, Σ j₂ : Fin (st a).toThickened.genus, Fin (B_tor a j₂))
  let eS : I_surf ≃ Fin (Fintype.card I_surf) := Fintype.equivFin I_surf
  let surf_all : Fin (Fintype.card I_surf) → Euc 2 → M := fun i =>
    match eS.symm i with
    | Sum.inl k => B_surf k
    | Sum.inr (Sum.inl ⟨a, b⟩) => surf_base a b
    | Sum.inr (Sum.inr ⟨a, j₂, b⟩) => surf_tor a j₂ b
  have hsurf_all_cd : ∀ i, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf_all i) := fun i => by
    dsimp only [surf_all]; cases h : eS.symm i with
    | inl k => exact hB_cd k
    | inr x => cases x with
      | inl p => exact hsb_cd p.1 p.2
      | inr q => exact hst_cd q.1 q.2.1 q.2.2
  let I_cur := Σ a : Fin N_st, Fin (st a).toThickened.genus
  let eC : I_cur ≃ Fin (Fintype.card I_cur) := Fintype.equivFin I_cur
  let curve_all : Fin (Fintype.card I_cur) → Euc 1 → M := fun i s =>
    let a := (eC.symm i).1
    let j₂ := (eC.symm i).2
    let g := (st a).toThickened.genus
    (st a).baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1, 0))
  have hcurve_all_cd : ∀ i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve_all i) := fun i =>
    (bdyV2_stage_seam_curve_smooth (st (eC.symm i).1) (eC.symm i).2).1
  -- Step 1C: Collar `B_surf` isolation (`ρ_1 ≤ ρ_c`) + ONE `03D1B` re-smoothing!
  obtain ⟨ρ_1, hρ10, hρ1_le, _, hΦ_disj1, hΦ_shell1, hCol_iso_B⟩ :=
    sub32Asm_collar_B_isolation hr hKpre_cl hρc0 hρc1 hΦ_sm hΦ_inj hΦ_disj_pre hΦ_shell
      hδ0 hδ_lt k_self (fun k => (hB_cd k).continuous) hΦ_sheetF hF_strip_clean hG_arc_off_B
  have hth1_sub : Metric.thickening ρ_1 parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.thickening_mono hρ1_le _
  let Q_all : Set M :=
    (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ∪
    (⋃ a : Fin N_st, (st a).toThickened.thickening)
  have hQ_cl : IsClosed Q_all :=
    (isClosed_iUnion_of_finite fun k =>
      ((isCompact_closedBall (0 : Euc 2) 1).image (hB_cd k).continuous).isClosed).union
    (isClosed_iUnion_of_finite fun a => (bdyV2_surfaceStage_thickening_isCompact (st a)).isClosed)
  have hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_1 parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q_all := by
    intro p hpInt hth hQ
    rcases hQ with hB | hSt
    · rcases Set.mem_iUnion.mp hB with ⟨k, v, hvCB, hBv⟩
      obtain ⟨_, s, t, _, _, hz_eq, _⟩ := hCol_iso_B _ hth k v hvCB hBv.symm
      have h1 : p 0 = s := by
        simpa [parabSheetF] using congrArg (fun z : Euc4 => z 1) hz_eq
      have h2 : p 1 = s ^ 2 - 1 := by
        simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hz_eq
      rw [← h1] at h2; linarith [hpInt.2.1]
    · rcases Set.mem_iUnion.mp hSt with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hΦ_disj_st a) ⟨_, hth1_sub hth, rfl⟩ ha
  obtain ⟨W, τ, hW_shell, _, hτ2, _, _, hW_tr, _, hW_cur, hW_bandQ, hW_outer_th, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip hKpre_cl
      hρ10 (lt_of_le_of_lt hρ1_le hρc1)
      (hΦ_sm.mono hth1_sub) (hΦ_inj.mono hth1_sub) (fun z hz => hΦ_bij z (hth1_sub hz))
      hΦ_disj1 hΦ_shell1 hf₂_cont hf₂_bdry hf₂_disj_pre hf₂_shell hδC0_pos
      hQ_cl hQ_col_clear hsurf_all_cd Set.finite_empty
      (K_c := fun _ => Metric.closedBall (0 : Euc 1) Real.pi)
      (fun _ => isCompact_closedBall _ _) hcurve_all_cd
  let U_W : Set (Euc 2) := (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) ⁻¹'
    Metric.thickening W.r_W parabLens4D
  obtain ⟨hUW_open, hLens_UW, hW_cd⟩ := r2b_wCore_contMDiffOn W
  change IsOpen U_W at hUW_open
  change parabLens2D ⊆ U_W at hLens_UW
  change ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore U_W at hW_cd
  have hW_bdry : ∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) :=
    fun p hp => r2b_wCore_bdry_eq W hp
  have hW_pre : Disjoint (W.wCore '' parabLens2D) K_pre :=
    Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ hK =>
      Set.disjoint_left.mp W.disj_K ⟨_, hLens_UW hp, hEq⟩ hK
  have hW_sh : ∀ p ∈ parabLens2D, dist (r p₀) (r (W.wCore p)) < c * η_r2W (r p₀) :=
    fun p hp => hW_shell (W.wCore p) ⟨_, hLens_UW hp, rfl⟩
  have hW_in_tau_st : ∀ (a : Fin N_st), ∀ p ∈ parabLens2D, W.wCore p ∈ (st a).toThickened.thickening →
      p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ := fun a p hp hst => by
    by_contra hτ
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · exact hW_bandQ p hball hτ (Or.inr (Set.mem_iUnion.mpr ⟨a, hst⟩))
    · have heq : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W.core_outer_eq_collarTwist p hp hball
      rw [heq] at hst
      exact Set.disjoint_left.mp (hΦ_disj_st a) ⟨_, hth1_sub (hW_outer_th p hp hball), rfl⟩ hst
  have hW_guard : ∀ a : Fin N_st, Disjoint (W.wCore '' parabLens2D)
      ((st a).baseMap '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ ClosedD2))) := by
    intro a; rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hz
    have h1 := hδg a (f₂ p) ⟨p, hp, rfl⟩ (W.wCore p) hz
    have h2 := hW_c0 p hp
    rw [dist_comm] at h2
    linarith [hδC0_le a, hδg0 a]
  have hW_seam : ∀ (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus),
      ∀ p ∈ parabLens2D, ∀ s ∈ Metric.closedBall (0 : Euc 1) Real.pi,
        W.wCore p ≠ (st a).baseMap (euc2ProdToEuc4
          (punctureCenter (st a).toThickened.genus j₂ +
            punctureRadius (st a).toThickened.genus • (r2bUnitCircle (s 0)).1, 0)) := by
    intro a j₂ p hp s hs hEq
    have hmem_st : W.wCore p ∈ (st a).toThickened.thickening :=
      hEq ▸ ((bdyV2_stage_seam_curve_smooth (st a) j₂).2.1 s).1
    have hcur := hW_cur (eC ⟨a, j₂⟩) p (hW_in_tau_st a p hp hmem_st) s hs
    dsimp only [curve_all] at hcur; rw [eC.symm_apply_apply] at hcur
    exact hcur hEq
  -- Transversality of `W.wCore` to all `A_base a` and all `torusPunctured2D`, plus interior/Q>1/16 checks:
  have hW_base_tr : ∀ a, ∀ p ∈ parabLens2D, ∀ x ∈ A_base a,
      W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u => (st a).baseMap (euc2ProdToEuc4 (u, 0))) W.wCore x p := by
    intro a p hp x hx hEq
    have hmem_st : W.wCore p ∈ (st a).toThickened.thickening := by
      rw [hEq, (st a).thickening_eq]; exact Or.inl ⟨_, hAbase_sub_pb a x hx, rfl⟩
    refine hsb_tr a W.wCore p (fun b u hu => ?_) x hx
    have htr := hW_tr (eS (Sum.inr (Sum.inl ⟨a, b⟩))) p (hW_in_tau_st a p hp hmem_st) u hu
    dsimp only [surf_all] at htr; rw [eS.symm_apply_apply] at htr; exact htr
  have hW_tor_tr : ∀ a j₂, ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      W.wCore p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) →
      IsManifoldTransverseAt 4
        (fun u => (st a).torusMap j₂ (r2bTorusLocalMap θ φ (euc2ProdToEuc4 (u, 0)))) W.wCore 0 p := by
    intro a j₂ p hp θ φ hq hEq
    have hmem_st : W.wCore p ∈ (st a).toThickened.thickening := by
      rw [hEq, (st a).thickening_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩)
    refine hst_tr a j₂ W.wCore p (fun b u hu => ?_) θ φ hq
    have htr := hW_tr (eS (Sum.inr (Sum.inr ⟨a, j₂, b⟩))) p (hW_in_tau_st a p hp hmem_st) u hu
    dsimp only [surf_all] at htr; rw [eS.symm_apply_apply] at htr; exact htr
  -- Finiteness & interior inclusion of `P_base_pre a`, `P_tor_pre a j₂`, and `P_MB_pre`:
  let P_base_pre (a : Fin N_st) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ x ∈ A_base a, W.wCore p = (st a).baseMap (euc2ProdToEuc4 (x, 0))}
  let P_tor_pre (a : Fin N_st) (j₂ : Fin (st a).toThickened.genus) : Set (Euc 2) :=
    {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D,
      W.wCore p = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}
  let P_MB_pre : Set (Euc 2) := {p ∈ parabLensInt2D | W.wCore p ∈ K_MB}
  have hPb_fin : ∀ a, (P_base_pre a).Finite := fun a =>
    sub32Asm_base_hits_finite (st a) (hAbase_cpt a) (hAbase_sub_pb a) hUW_open hLens_UW hW_cd (hW_base_tr a)
  have hPt_fin : ∀ a j₂, (P_tor_pre a j₂).Finite := fun a j₂ =>
    sub32Asm_torus_hits_finite (st a) j₂ hUW_open hLens_UW hW_cd (hW_tor_tr a j₂)
  have hPMB_fin : P_MB_pre.Finite := by
    refine sub32Asm_finite_int_MB_hits_of_resmooth W hτ2 k_self hB_cd
      (fun p hpInt hpMB => by
        obtain ⟨k, u, hu, hEq⟩ := hKMB_cov (W.wCore p) hpMB (hW_sh p (parabLensInt2D_subset_parabLens2D hpInt))
        exact ⟨k, u, hu, hEq.symm⟩)
      (fun k p hp u hu => by
        have htr := hW_tr (eS (Sum.inl k)) p hp u hu
        dsimp only [surf_all] at htr; rw [eS.symm_apply_apply] at htr; exact htr)
      (fun p hball hnotτ hpMB => by
        have hpL : p ∈ parabLens2D := by
          rcases hball with ⟨q, hq, rfl⟩
          have hq1 : ‖q‖ ≤ 1 := (mem_ball_zero_iff.mp hq).le.trans (by
            have : 0 ≤ W.ε ^ 2 / 8 := by positivity
            linarith)
          have hε4 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
          exact parabLensInt2D_subset_parabLens2D
            (lensInnerMap_mem_intLens W.hε_pos hε4 (mem_closedBall_zero_iff.mpr hq1))
        obtain ⟨k, u, hu, hEq⟩ := hKMB_cov (W.wCore p) hpMB (hW_sh p hpL)
        exact hW_bandQ p hball hnotτ (Or.inl (Set.mem_iUnion.mpr ⟨k, u, hu, hEq⟩)))
      hW_outer_th
      (fun z hz k v hv hEq => by
        obtain ⟨hk, s, t, _, _, hze, _⟩ := hCol_iso_B z hz k v hv hEq
        exact ⟨hk, s, t, hze⟩)
  have hMem_int_of_st : ∀ (a : Fin N_st) (p : Euc 2), p ∈ parabLens2D →
      W.wCore p ∈ (st a).toThickened.thickening → p ∈ parabLensInt2D := fun a p hp hst => by
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso
      rw [hW_bdry p hbd] at hst
      exact Set.disjoint_left.mp (hΦ_disj_st a)
        ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨by simp, by simp, hbd.1, hbd.2⟩, rfl⟩ hst
    · refine ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2.1 ?_, lt_of_le_of_ne hp.2.2 ?_⟩
      · intro habs; have : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hp.1, Or.inl (by linarith [hp.2.1, hp.2.2])⟩
      · intro hlo; exact hbd ⟨hp.1, Or.inl hlo.symm⟩
      · intro hhi; exact hbd ⟨hp.1, Or.inr hhi⟩
  have hPb_int : ∀ a, P_base_pre a ⊆ parabLensInt2D := fun a p ⟨hp, x, hx, hEq⟩ =>
    hMem_int_of_st a p hp (by rw [hEq, (st a).thickening_eq]; exact Or.inl ⟨_, hAbase_sub_pb a x hx, rfl⟩)
  have hPt_int : ∀ a j₂, P_tor_pre a j₂ ⊆ parabLensInt2D := fun a j₂ p ⟨hp, q, hq, hEq⟩ =>
    hMem_int_of_st a p hp (by
      rw [hEq, (st a).thickening_eq]
      exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, _, ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩))
  -- Step 2: ONE distinct-`x` shear `ψ` on `P_all_pre := (⋃ a, P_base_pre a) ∪ (⋃ a j₂, P_tor_pre a j₂) ∪ P_MB_pre`!
  let P_all_pre : Set (Euc 2) := (⋃ a, P_base_pre a) ∪ (⋃ a, ⋃ j₂, P_tor_pre a j₂) ∪ P_MB_pre
  have hPall_fin : P_all_pre.Finite :=
    ((Set.finite_iUnion hPb_fin).union
      (Set.finite_iUnion fun a => Set.finite_iUnion (hPt_fin a))).union hPMB_fin
  have hPall_int : P_all_pre ⊆ parabLensInt2D :=
    Set.union_subset
      (Set.union_subset (Set.iUnion_subset hPb_int) (Set.iUnion_subset fun a => Set.iUnion_subset (hPt_int a)))
      fun _ h => h.1
  obtain ⟨δ_bdry, ψ, hδb0, hψ_fix, hψ_lens, hψ_int, hψ_injX⟩ :=
    r2b_exists_distinct_x_shear_parabLens2D hPall_fin hPall_int
  have hψsymm_lens : ∀ q : Euc 2, q ∈ parabLens2D ↔ ψ.toEquiv.symm q ∈ parabLens2D := fun q => by
    have := hψ_lens (ψ.toEquiv.symm q); simpa using this.symm
  have hψsymm_int : ∀ q : Euc 2, q ∈ parabLensInt2D ↔ ψ.toEquiv.symm q ∈ parabLensInt2D := fun q => by
    have := hψ_int (ψ.toEquiv.symm q); simpa using this.symm
  have hψsymm_bdry : ∀ q ∈ parabLensBdry2D, ψ.toEquiv.symm q = q := fun q hq => by
    have h1 := hψ_fix q (Or.inl (Metric.self_subset_thickening hδb0 parabLensBdry2D hq))
    exact (Equiv.symm_apply_eq ψ.toEquiv).mpr h1.symm
  let U_f : Set (Euc 2) := ψ.toEquiv.symm ⁻¹' U_W
  let f_sh : Euc 2 → M := W.wCore ∘ ψ.toEquiv.symm
  have hfsh_img_eq : f_sh '' parabLens2D = W.wCore '' parabLens2D := by
    ext y; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨ψ.toEquiv.symm q, (hψsymm_lens q).mp hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨ψ.toEquiv p, (hψ_lens p).mp hp, by simp [f_sh]⟩
  refine ⟨η_rim, U_f, f_sh,
    fun a => ⟨hηr0 a, hηr_le a⟩,
    hUW_open.preimage ψ.contDiff_invFun.continuous,
    fun q hq => hLens_UW ((hψsymm_lens q).mp hq),
    hW_cd.comp ψ.contDiff_invFun.contMDiff.contMDiffOn fun _ h => h,
    fun q hq => by dsimp only [f_sh]; rw [Function.comp_apply, hψsymm_bdry q hq]; exact hW_bdry q hq,
    hfsh_img_eq ▸ hW_pre,
    fun q hq => hW_sh (ψ.toEquiv.symm q) ((hψsymm_lens q).mp hq),
    fun a => hfsh_img_eq ▸ hW_guard a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have hEq : {p ∈ parabLens2D | ∃ x ∈ A_base a, f_sh p = (st a).baseMap (euc2ProdToEuc4 (x, 0))} =
        ψ.toEquiv '' P_base_pre a := by
      ext q; constructor
      · rintro ⟨hq, x, hx, hfx⟩
        exact ⟨ψ.toEquiv.symm q, ⟨(hψsymm_lens q).mp hq, x, hx, hfx⟩, ψ.toEquiv.apply_symm_apply q⟩
      · rintro ⟨p, ⟨hp, x, hx, hfp⟩, rfl⟩
        exact ⟨(hψ_lens p).mp hp, x, hx, by simpa [f_sh] using hfp⟩
    dsimp only; rw [hEq]
    refine ⟨(hPb_fin a).image _, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; exact (hψ_int p).mp (hPb_int a hp)
  · intro a q hq x hx hfq
    let p := ψ.toEquiv.symm q
    have hp : p ∈ parabLens2D := (hψsymm_lens q).mp hq
    have hx_lt1 : ‖x‖ < 1 - η_rim a / 2 := lt_of_le_of_ne hx.1 fun heq => by
      have hxBg : x ∈ {u : Euc 2 | 1 - η_rim a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
        ⟨by linarith [hηr0 a], by linarith [hηr0 a]⟩
      exact Set.disjoint_left.mp (hW_guard a) ⟨p, hp, rfl⟩
        ⟨_, ⟨(x, 0), ⟨hxBg, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hfq.symm⟩
    have hx_lt2 : ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖x - punctureCenter (st a).toThickened.genus j₂‖ :=
      fun j₂ => lt_of_le_of_ne (hx.2 j₂) fun heq => by
        obtain ⟨s, hs, hse⟩ := (bdyV2_stage_seam_curve_smooth (st a) j₂).2.2 x heq.symm
        exact hW_seam a j₂ p hp s hs (hfq.trans hse)
    have hx_int : x ∈ interior (A_base a) := by
      let O : Set (Euc 2) := {w : Euc 2 | ‖w‖ < 1 - η_rim a / 2} ∩
        ⋂ j₂ : Fin (st a).toThickened.genus,
          {w : Euc 2 | punctureRadius (st a).toThickened.genus <
            ‖w - punctureCenter (st a).toThickened.genus j₂‖}
      have hO : IsOpen O :=
        (isOpen_lt continuous_norm continuous_const).inter <|
          isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact mem_interior.mpr ⟨O, fun w ⟨h1, h2⟩ => ⟨h1.le, fun j₂ => (Set.mem_iInter.mp h2 j₂).le⟩,
        hO, ⟨hx_lt1, Set.mem_iInter.mpr hx_lt2⟩⟩
    exact ⟨hx_int, hx_lt1, hx_lt2,
      sub32Asm_transv_comp_diffeo ψ (hW_cd.contMDiffAt (hUW_open.mem_nhds (hLens_UW hp)))
        (hW_base_tr a p hp x hx hfq)⟩
  · intro a j₂
    have hEq : {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D,
          f_sh p = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0)} =
        ψ.toEquiv '' P_tor_pre a j₂ := by
      ext q; constructor
      · rintro ⟨hq, t, ht, hft⟩
        exact ⟨ψ.toEquiv.symm q, ⟨(hψsymm_lens q).mp hq, t, ht, hft⟩, ψ.toEquiv.apply_symm_apply q⟩
      · rintro ⟨p, ⟨hp, t, ht, hfp⟩, rfl⟩
        exact ⟨(hψ_lens p).mp hp, t, ht, by simpa [f_sh] using hfp⟩
    dsimp only; rw [hEq]
    refine ⟨(hPt_fin a j₂).image _, ?_⟩
    rintro _ ⟨p, hp, rfl⟩; exact (hψ_int p).mp (hPt_int a j₂ hp)
  · intro a j₂ q hq θ φ hθφ hfq
    let p := ψ.toEquiv.symm q
    have hp : p ∈ parabLens2D := (hψsymm_lens q).mp hq
    have hQ_gt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      refine lt_of_le_of_ne hθφ fun heq => ?_
      let α := ((st a).seamParam j₂).symm ⟨(θ, φ), heq.symm⟩
      have hsp : ((st a).seamParam j₂ α).1 = (θ, φ) :=
        congrArg Subtype.val (((st a).seamParam j₂).apply_symm_apply _)
      have hgl := (st a).seam_glue j₂ ⟨(boundaryS1ToD2 α, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), α.2⟩
      have hgl' : (st a).baseMap (euc2ProdToEuc4
            (punctureCenter (st a).toThickened.genus j₂ +
              punctureRadius (st a).toThickened.genus • α.1, 0)) =
          (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) :=
        hgl.trans (congrArg (fun z => (st a).torusMap j₂ (torusThickMap z.1.1 z.2.1 0)) hsp)
      have hrad : ‖(punctureCenter (st a).toThickened.genus j₂ +
            punctureRadius (st a).toThickened.genus • α.1) -
          punctureCenter (st a).toThickened.genus j₂‖ = punctureRadius (st a).toThickened.genus := by
        rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (punctureRadius_pos (st a).genus_pos).le,
          norm_eq_one_of_boundaryS1, mul_one]
      obtain ⟨s, hs, hse⟩ := (bdyV2_stage_seam_curve_smooth (st a) j₂).2.2 _ hrad
      exact hW_seam a j₂ p hp s hs ((hfq.trans hgl'.symm).trans hse)
    exact ⟨hQ_gt,
      sub32Asm_transv_comp_diffeo ψ (hW_cd.contMDiffAt (hUW_open.mem_nhds (hLens_UW hp)))
        (hW_tor_tr a j₂ p hp θ φ hθφ hfq)⟩
  · have hEq : {p ∈ parabLensInt2D | f_sh p ∈ K_MB} = ψ.toEquiv '' P_MB_pre := by
      ext q; constructor
      · rintro ⟨hq, hqM⟩
        exact ⟨ψ.toEquiv.symm q, ⟨(hψsymm_int q).mp hq, hqM⟩, ψ.toEquiv.apply_symm_apply q⟩
      · rintro ⟨p, ⟨hp, hpM⟩, rfl⟩
        exact ⟨(hψ_int p).mp hp, by simpa [f_sh] using hpM⟩
    rw [hEq]; exact hPMB_fin.image _
  · intro q hq hlt htop hqMB
    have hq_bdry : q ∈ parabLensBdry2D := ⟨hlt.le, Or.inr htop⟩
    have hfq : f_sh q = Φ_col (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), q 0])) := by
      have h1 : f_sh q = Φ_col (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) := by
        dsimp only [f_sh]; rw [Function.comp_apply, hψsymm_bdry q hq_bdry]; exact hW_bdry q hq_bdry
      rw [h1]; congr 1; ext i; fin_cases i
      · rfl
      · rfl
      · exact htop
      · rfl
    obtain ⟨k, u, hu, hBu⟩ := hKMB_cov (f_sh q) hqMB (hW_sh (ψ.toEquiv.symm q) ((hψsymm_lens q).mp hq))
    exact hG_arc_off_B k u hu (q 0) hlt (hBu.trans hfq)
  · have hSub : ((⋃ a, {p ∈ parabLens2D | ∃ x ∈ A_base a, f_sh p = (st a).baseMap (euc2ProdToEuc4 (x, 0))}) ∪
        (⋃ a, ⋃ j₂, {p ∈ parabLens2D | ∃ q ∈ torusPunctured2D,
          f_sh p = (st a).torusMap j₂ (torusThickMap q.1.1 q.2.1 0)}) ∪
        {p ∈ parabLensInt2D | f_sh p ∈ K_MB}) ⊆ ψ.toEquiv '' P_all_pre := by
      rintro q ((hB | hT) | hM)
      · rcases Set.mem_iUnion.mp hB with ⟨a, hq, x, hx, hfx⟩
        exact ⟨ψ.toEquiv.symm q, Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨a, (hψsymm_lens q).mp hq, x, hx, hfx⟩)),
          ψ.toEquiv.apply_symm_apply q⟩
      · rcases Set.mem_iUnion.mp hT with ⟨a, ha⟩; rcases Set.mem_iUnion.mp ha with ⟨j₂, hq, t, ht, hft⟩
        exact ⟨ψ.toEquiv.symm q, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨j₂,
          (hψsymm_lens q).mp hq, t, ht, hft⟩⟩)), ψ.toEquiv.apply_symm_apply q⟩
      · exact ⟨ψ.toEquiv.symm q, Or.inr ⟨(hψsymm_int q).mp hM.1, hM.2⟩, ψ.toEquiv.apply_symm_apply q⟩
    refine Set.InjOn.mono hSub ?_
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    exact congrArg ψ.toEquiv (hψ_injX hp₁ hp₂ hEq)

end GBResmoothAndShear

#print axioms sub32Asm_transv_comp_diffeo
#print axioms sub32Asm_base_hits_finite
#print axioms sub32Asm_torus_hits_finite
#print axioms sub32Asm_gb_resmooth_and_shear

end Poincare4DModern.Core.Sub32Asm
