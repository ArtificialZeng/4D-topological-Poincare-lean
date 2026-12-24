import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_24_NarrowMonotoneNeckStep4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma cdx24P2_base_open_disj_torus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    {u : Euc 2} (hu1 : ‖u‖ < 1) (huret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖)
    (v : ClosedD2) (j : Fin (S1.C l).g) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉
      (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro hj
  let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
  have hinter : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p0) ∈
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 ''
        {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
      ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    ⟨⟨handleToEuc4 p0, ⟨p0, fun m => (huret m).le, rfl⟩, rfl⟩, hj⟩
  rw [(S1.t l).hbase_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
  have hp_ret : ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; exact hpj.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) ((p.1 : Euc 2) - (S1.C l).u j)
      rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) =
          (S1.C l).u m - p.1 by abel, norm_sub_rev ((S1.C l).u m) p.1, hpj] at htri
      linarith
  have hz := ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.1
    ⟨p, hp_ret, rfl⟩ ⟨p0, fun m => (huret m).le, rfl⟩ hEq
  have huEq : (p.1 : Euc 2) = u := by
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
      congrArg (fun z => (euc4ToEuc2Prod z).1) hz
  change ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j at hpj
  rw [huEq] at hpj; linarith [huret j]

set_option maxHeartbeats 2200000 in
/-- A retained-base meridian needs only a safe path and fibrewise clearance
at the contraction sphere, not disjointness of the entire retained base
from the guard. The compact projection of all blocked fibres is removed
from the trim. -/
theorem cdx24P2_base_meridian_of_safe_path
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (Φ : SmoothEucDiffeo 4) (ε_max : ℝ) (hεmax0 : 0 < ε_max)
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) ∧ ‖v‖ < 7 / 4) →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (hΦ_iff : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 + 2 * ε_max →
      ((S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = (ownProbe.x₀ l).1))
    (hΦ_Kret : Φ.toEquiv '' (euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
          Metric.closedBall (0 : Euc 2) 1)) =
      euc2ProdToEuc4 ''
        ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} ×ˢ
          Metric.closedBall (0 : Euc 2) 1))
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hSph_shell : Set.range sph_l.sphere.core ⊆ U_shell)
    (hSphereFiber : ∀ u v w : Euc 2, ‖u‖ ≤ 1 →
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖) →
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ Set.range sph_l.sphere.core →
      (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u, w))) ∉ K_ext)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    {u₀ : Euc 2}
    (α : C(unitInterval, Euc 2)) (hα0 : α 0 = u₀)
    (hα1 : α 1 = euc4FstCLM (Φ.toEquiv.symm (euc2ProdToEuc4 (sph_l.x_hit.1, 0))))
    (hα_pos : ∀ t : unitInterval, ‖α t‖ < 1 ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖α t - (S1.C l).u j‖) ∧
      α t ≠ (ownProbe.x₀ l).1)
    (hα_clear : ∀ t : unitInterval, ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (α t, v.1))) ∉ K_ext) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_base : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_base (boundaryS1ToD2 z) =
            (S1.B.base l).F (S1.ρ l) (Φ.toEquiv (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)))) ∧
          Disjoint (Set.range D_base) (K_ext ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_base ⊆ U_shell := by
  let F := (S1.B.base l).F (S1.ρ l)
  let F_str : Euc4 → M := F ∘ Φ.toEquiv
  let UF_str : Set Euc4 := Φ.toEquiv ⁻¹' (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖}
  have hAret_cl : IsClosed A_ret := by
    have hEq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 j ≤ ‖u - (S1.C l).u j‖} := by
      ext u; simp [A_ret]
    rw [hEq]; exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_handle : K_ret = handleToEuc4 ''
      {p : StandardHandle | ∀ j, (S1.δ l).1 j ≤ ‖(p.1 : Euc 2) - (S1.C l).u j‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hFstr_ret : F_str '' K_ret = S1.B.swarmRetainedBase S1.ρ l := by
    change (F ∘ Φ.toEquiv) '' K_ret = _
    rw [Set.image_comp]
    have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
    rw [hΦK, hKret_handle]; rfl
  have hKret_UF : K_ret ⊆ UF_str := fun z hz => by
    change Φ.toEquiv z ∈ (S1.B.base l).UF (S1.ρ l)
    have hΦz : Φ.toEquiv z ∈ K_ret := by
      have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
      rw [← hΦK]; exact ⟨z, hz, rfl⟩
    rw [hKret_handle] at hΦz
    exact hOK.2.2.2.1 hΦz
  have hKret_inj : Set.InjOn F_str K_ret := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
    have h1 : Φ.toEquiv z₁ ∈ K_ret := by rw [← hΦK]; exact ⟨z₁, hz₁, rfl⟩
    have h2 : Φ.toEquiv z₂ ∈ K_ret := by rw [← hΦK]; exact ⟨z₂, hz₂, rfl⟩
    rw [hKret_handle] at h1 h2
    exact Φ.toEquiv.injective (hOK.2.2.2.2.1 h1 h2 hEq)
  have hUFstr_open : IsOpen UF_str := hOK.1.preimage Φ.contDiff_toFun.continuous
  have hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_str UF_str :=
    hOK.2.1.comp Φ.contDiff_toFun.contMDiff.contMDiffOn fun _ hz => hz
  have hΦ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (Φ.toEquiv : Euc4 → Euc4) z) := fun z => by
    have hc := fderiv_comp z (Φ.contDiff_invFun.differentiable (by simp) (Φ.toEquiv z))
      (Φ.contDiff_toFun.differentiable (by simp) z)
    rw [show (Φ.toEquiv.symm : Euc4 → Euc4) ∘ Φ.toEquiv = id from funext Φ.toEquiv.symm_apply_apply,
      fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ (Φ.toEquiv : Euc4 → Euc4) z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2; rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFstr_bij : ∀ z ∈ UF_str, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_str z) ∘ F_str) z) := by
    intro z hz
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F (Φ.toEquiv z))) (chartAt Euc4 (F (Φ.toEquiv z))).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hdF : DifferentiableAt ℝ (chartAt Euc4 (F (Φ.toEquiv z)) ∘ F) (Φ.toEquiv z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((he_on.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp
          (Φ.toEquiv z) (hOK.2.1.contMDiffAt (hOK.1.mem_nhds hz)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F (Φ.toEquiv z)) ∘ F) ∘ Φ.toEquiv) z)
    rw [fderiv_comp z hdF (Φ.contDiff_toFun.differentiable (by simp) z)]
    exact (hOK.2.2.1 (Φ.toEquiv z) hz).comp (hΦ_bij z)
  -- Induced 2D diffeomorphism `φ₀ u := euc4FstCLM (Φ (u, 0))` on the zero section `v = 0`.
  let φ₀ : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, 0)))
  let φ₀i : Euc 2 → Euc 2 := fun u => euc4FstCLM (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))
  have hΦ_z0 : ∀ u : Euc 2, Φ.toEquiv (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ₀ u, 0) := fun u => by
    have hs := hΦ_snd (euc2ProdToEuc4 (u, 0))
    have hs0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    rw [hs0] at hs
    ext i; fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun v : Euc 2 => v 0) hs
    · exact congrArg (fun v : Euc 2 => v 1) hs
  have hΦi_z0 : ∀ u : Euc 2, Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (φ₀i u, 0) := fun u => by
    have hs := hΦ_snd (Φ.toEquiv.symm (euc2ProdToEuc4 (u, 0)))
    rw [Φ.toEquiv.apply_symm_apply] at hs
    have hs0 : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
    rw [hs0] at hs
    ext i; fin_cases i
    · rfl
    · rfl
    · exact congrArg (fun v : Euc 2 => v 0) hs.symm
    · exact congrArg (fun v : Euc 2 => v 1) hs.symm
  have hφ₀_left : ∀ u, φ₀i (φ₀ u) = u := fun u => by
    dsimp only [φ₀i]; rw [← hΦ_z0 u, Φ.toEquiv.symm_apply_apply]
    exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
  have hφ₀_right : ∀ u, φ₀ (φ₀i u) = u := fun u => by
    dsimp only [φ₀]; rw [← hΦi_z0 u, Φ.toEquiv.apply_symm_apply]
    exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
  let x_hit_str : Euc 2 := φ₀i sph_l.x_hit.1
  have hα1_str : α 1 = x_hit_str := hα1
  have hHit_str_eq : F_str (euc2ProdToEuc4 (x_hit_str, 0)) = sph_l.sphere.core swarmContractionHitPole := by
    change F (Φ.toEquiv (euc2ProdToEuc4 (φ₀i sph_l.x_hit.1, 0))) = _
    rw [← hΦi_z0, Φ.toEquiv.apply_symm_apply]
    exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l sph_l.x_hit).trans sph_l.hit_eq.symm
  have hBall_in : ∀ u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l),
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j + ownProbe.δ₀ l < ‖u - (S1.C l).u j‖ := fun u hu => by
    have hdu : ‖u - (ownProbe.x₀ l).1‖ < 3 * ownProbe.δ₀ l := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    refine ⟨by have := norm_add_le (u - (ownProbe.x₀ l).1) (ownProbe.x₀ l).1; rw [sub_add_cancel] at this; linarith [ownProbe.hx₀_band l, ownProbe.hδ₀_pos l, (S1.B.a_room l).1, (S1.B.a_room l).2],
      fun j => by
        have hle_rm : (S1.δ l).1 j ≤ (S1.C l).radiusMax j := ((S1.δ l).2 j).2
        have htri := norm_sub_norm_le ((ownProbe.x₀ l).1 - (S1.C l).u j) ((ownProbe.x₀ l).1 - u)
        rw [show ((ownProbe.x₀ l).1 - (S1.C l).u j) - ((ownProbe.x₀ l).1 - u) =
            u - (S1.C l).u j by abel, norm_sub_rev (ownProbe.x₀ l).1 u] at htri
        linarith [ownProbe.hx₀_punc l j]⟩
  have hxstr_open : ‖x_hit_str‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖x_hit_str - (S1.C l).u j‖ := by
    by_cases hb : x_hit_str ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
    · have hi := hBall_in _ hb
      exact ⟨hi.1, fun j => by linarith [hi.2 j, ownProbe.hδ₀_pos l]⟩
    · have hfix : φ₀ x_hit_str = x_hit_str := by
        show euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (x_hit_str, 0))) = x_hit_str
        rw [hΦ_out x_hit_str 0 fun h => hb h.1]
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (x_hit_str, 0))).1 = x_hit_str
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hφ₀_right] at hfix; rw [← hfix]
      exact ⟨mem_ball_zero_iff.mp sph_l.x_hit_open, sph_l.x_hit_ret⟩
  have hxstr_ne : x_hit_str ≠ (ownProbe.x₀ l).1 := fun h => by
    have hNS : F_str (euc2ProdToEuc4 (x_hit_str, 0)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l :=
      (hΦ_iff x_hit_str 0 hxstr_open.1.le (by simp; linarith)).mpr h
    rw [hHit_str_eq] at hNS
    exact Set.disjoint_left.mp sph_l.clear_stage4Obs ⟨swarmContractionHitPole, rfl⟩
      (Or.inr (Set.mem_iUnion.mpr ⟨l, hNS⟩))
  -- Trim `A_in ⊆ A_ret` separating `F_str '' (A_in × D²)` from `∂D²`, all seams `K_tor`, AND `{x₀ l}`!
  let K_tor : Set M := ⋃ j : Fin (S1.C l).g, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j =>
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hSph_cl : IsClosed (Set.range sph_l.sphere.core) :=
    (isCompact_range sph_l.sphere.core.continuous).isClosed
  have hSph_disj_Ktor : Disjoint (Set.range sph_l.sphere.core) K_tor :=
    disjoint_iUnion_right.mpr fun j => sph_l.clear_stage1Tor l j
  have hFstr_bdy_out : ∀ (u : Euc 2) (v : Euc 2), ‖u‖ = 1 → ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 (u, v)) ∉ Set.range sph_l.sphere.core := fun u v hu1 hv => by
    have hnotb : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb =>
      (hBall_in u hb).1.ne hu1
    have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hnotb h.1]
    rw [hfix]
    have h2 : (1 / 2 : ℝ) • u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
    let p_col : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • u, h2⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
    have hcol_eq : (Qv.Q.S.outerCollar l).collarMap p_col = F (euc2ProdToEuc4 (u, v)) := by
      rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p_col (by
        change ‖(1 / 2 : ℝ) • u‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num)]
      congr 1; ext i; fin_cases i <;>
        simp [euc2ProdToEuc4, p_col, smul_smul]
    rw [← hcol_eq]; exact fun hS => Set.disjoint_left.mp (sph_l.clear_outerCollar l) hS ⟨p_col, rfl⟩
  have hFstr_seam_out : ∀ (j : Fin (S1.C l).g) (u v : Euc 2), u ∈ A_ret →
      ‖u - (S1.C l).u j‖ = (S1.δ l).1 j → ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 (u, v)) ∈ K_tor := fun j u v hu hdj hv => by
    have hnotb : u ∉ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := fun hb => by
      linarith [(hBall_in u hb).2 j, ownProbe.hδ₀_pos l]
    have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
      dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hnotb h.1]
    rw [hfix]; refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    have hmem : F (euc2ProdToEuc4 (u, v)) ∈ F '' (handleToEuc4 ''
        {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1⟩,
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), hdj, rfl⟩, rfl⟩
    rw [← (S1.t l).hbase_inter_torus j] at hmem; exact hmem.2
  have hFstr_x0_out : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      F_str (euc2ProdToEuc4 ((ownProbe.x₀ l).1, v)) ∉ Set.range sph_l.sphere.core := fun v hv hS =>
    Set.disjoint_left.mp sph_l.clear_stage4Obs hS
      (Or.inr (Set.mem_iUnion.mpr ⟨l, (hΦ_iff (ownProbe.x₀ l).1 v
        (mem_closedBall_zero_iff.mp (ownProbe.x₀ l).2) (by linarith)).mpr rfl⟩))
  -- Single compact bad locus `B_bad ⊆ A_ret` missed by `sph_l.sphere.core` and `range α`!
  let B_geom : Set (Euc 2) :=
    {u ∈ A_ret | ‖u‖ = 1 ∨ (∃ j : Fin (S1.C l).g, ‖u - (S1.C l).u j‖ = (S1.δ l).1 j) ∨
      u = (ownProbe.x₀ l).1}
  have hBgeom_cl : IsClosed B_geom := by
    have hEq : B_geom = A_ret ∩ ({u : Euc 2 | ‖u‖ = 1} ∪
        ((⋃ j : Fin (S1.C l).g, {u : Euc 2 | ‖u - (S1.C l).u j‖ = (S1.δ l).1 j}) ∪
          {(ownProbe.x₀ l).1})) := by
      ext u; simp [B_geom]; tauto
    rw [hEq]
    exact hAret_cl.inter ((isClosed_eq continuous_norm continuous_const).union
      ((isClosed_iUnion_of_finite fun j =>
        isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).union isClosed_singleton))
  have hBgeom_cpt : IsCompact B_geom := hAret_cpt.of_isClosed_subset hBgeom_cl fun _ h => h.1
  -- Closed angular projection of every obstructed normal fibre.
  let F_prod : Euc 2 × Euc 2 → M := fun uv => F_str (euc2ProdToEuc4 uv)
  have hFprod : ContinuousOn F_prod (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
    hFstr_cd.continuousOn.comp euc2ProdToEuc4CLM.continuous.continuousOn
      (fun uv huv => hKret_UF ⟨uv,huv,rfl⟩)
  let B_guard : Set (Euc 2) := Prod.fst ''
    ((A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ∩ F_prod ⁻¹' K_ext)
  have hprod_cpt : IsCompact (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
    hAret_cpt.prod (isCompact_closedBall _ _)
  have hBg_cpt : IsCompact B_guard :=
    (hprod_cpt.of_isClosed_subset
      (hFprod.preimage_isClosed_of_isClosed hprod_cpt.isClosed hK_cl) Set.inter_subset_left).image continuous_fst
  let B_bad := B_geom ∪ B_guard
  have hBbad_cl : IsClosed B_bad := hBgeom_cl.union hBg_cpt.isClosed
  have hBbad_cpt : IsCompact B_bad := hBgeom_cpt.union hBg_cpt
  let K_bad4 : Set Euc4 := euc2ProdToEuc4 '' (B_bad ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKbad4_cpt : IsCompact K_bad4 :=
    (hBbad_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKbad4_cpt.exists_thickening_subset_open
    (hFstr_cd.continuousOn.isOpen_inter_preimage hUFstr_open hSph_cl.isOpen_compl)
    (by
      rintro _ ⟨⟨u, v⟩, ⟨hbad, hv⟩, rfl⟩
      rcases hbad with ⟨huA,hbad⟩ | ⟨⟨u,w⟩,⟨⟨huA,hw⟩,hKw⟩,rfl⟩
      · refine ⟨hKret_UF ⟨(u, v), ⟨huA, hv⟩, rfl⟩, ?_⟩
        rcases hbad with h1 | ⟨j, hj⟩ | hx0
        · exact hFstr_bdy_out u v h1 (mem_closedBall_zero_iff.mp hv)
        · exact fun hS => Set.disjoint_left.mp hSph_disj_Ktor hS
            (hFstr_seam_out j u v huA hj (mem_closedBall_zero_iff.mp hv))
        · subst hx0; exact hFstr_x0_out v (mem_closedBall_zero_iff.mp hv)
      · refine ⟨hKret_UF ⟨(u,v),⟨huA,hv⟩,rfl⟩, fun hs => ?_⟩
        exact hSphereFiber u v w huA.1 huA.2 (mem_closedBall_zero_iff.mp hv)
          (mem_closedBall_zero_iff.mp hw) hs hKw)
  -- Choose positive margin `δ_s` smaller than `r_b / 2` and `dist (range α) B_bad / 2`!
  have hBbad_ne : B_bad.Nonempty :=
    ⟨(ownProbe.x₀ l).1, Or.inl
     ⟨⟨(hBall_in _ (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))).1.le,
       fun j => by linarith [(hBall_in _ (Metric.mem_ball_self (by linarith [ownProbe.hδ₀_pos l]))).2 j,
         ownProbe.hδ₀_pos l]⟩, Or.inr (Or.inr rfl)⟩⟩
  have hα_not_bad : ∀ t : unitInterval, α t ∉ B_bad := by
    intro t hb
    rcases hb with ⟨_,hbad⟩ | ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hK⟩,he⟩
    · rcases hbad with h1 | ⟨j, hj⟩ | hx0
      · exact (hα_pos t).1.ne h1
      · exact ((hα_pos t).2.1 j).ne' hj
      · exact (hα_pos t).2.2 hx0
    · change u = α t at he
      subst u
      exact hα_clear t ⟨v,hv⟩ hK
  obtain ⟨t_m, _, ht_m⟩ := isCompact_univ.exists_isMinOn ⟨0, Set.mem_univ 0⟩
    ((Metric.continuous_infDist_pt B_bad).comp α.continuous).continuousOn
  have hdα0 : 0 < Metric.infDist (α t_m) B_bad :=
    (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mp (hα_not_bad t_m)
  let δ_s : ℝ := min (r_b / 2) (Metric.infDist (α t_m) B_bad / 2)
  have hδs0 : 0 < δ_s := lt_min (half_pos hrb0) (half_pos hdα0)
  let A_in : Set (Euc 2) := {u ∈ A_ret | δ_s ≤ Metric.infDist u B_bad}
  have hAin_cl : IsClosed A_in := hAret_cl.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt B_bad))
  have hAin_cpt : IsCompact A_in := hAret_cpt.of_isClosed_subset hAin_cl fun _ h => h.1
  have hAin_sub : A_in ⊆ A_ret := fun _ h => h.1
  have hAin_strict : ∀ u ∈ A_in, ‖u‖ < 1 ∧
      (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖u - (S1.C l).u j‖) ∧ u ≠ (ownProbe.x₀ l).1 := fun u hu => by
    have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr (lt_of_lt_of_le hδs0 hu.2)
    refine ⟨lt_of_le_of_ne hu.1.1 fun h => hnb (Or.inl ⟨hu.1, Or.inl h⟩),
      fun j => lt_of_le_of_ne (hu.1.2 j) fun h => hnb (Or.inl ⟨hu.1, Or.inr (Or.inl ⟨j, h.symm⟩)⟩),
      fun h => hnb (Or.inl ⟨hu.1, Or.inr (Or.inr h)⟩)⟩
  have hAin_int : ∀ u ∈ A_ret, δ_s < Metric.infDist u B_bad → u ∈ interior A_in := fun u huA hgt => by
    let U_in : Set (Euc 2) :=
      {w : Euc 2 | ‖w‖ < 1 ∧ (∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖w - (S1.C l).u j‖) ∧
        δ_s < Metric.infDist w B_bad}
    have hUin_open : IsOpen U_in := by
      have hEq : U_in = {w : Euc 2 | ‖w‖ < 1} ∩
          ((⋂ j : Fin (S1.C l).g, {w : Euc 2 | (S1.δ l).1 j < ‖w - (S1.C l).u j‖}) ∩
            {w : Euc 2 | δ_s < Metric.infDist w B_bad}) := by
        ext w; simp [U_in]
      rw [hEq]
      exact (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt continuous_const (Metric.continuous_infDist_pt B_bad)))
    have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr (hδs0.trans hgt)
    exact interior_maximal (s := A_in) (t := U_in)
      (fun w hw => ⟨⟨hw.1.le, fun j => (hw.2.1 j).le⟩, hw.2.2.le⟩) hUin_open
      ⟨lt_of_le_of_ne huA.1 fun h => hnb (Or.inl ⟨huA, Or.inl h⟩),
       fun j => lt_of_le_of_ne (huA.2 j) fun h => hnb (Or.inl ⟨huA, Or.inr (Or.inl ⟨j, h.symm⟩)⟩), hgt⟩
  have hAin_avoid : Disjoint (F_str '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      (K_ext ∪ K_tor) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ (hKe | hKt)
    · have hnb : u ∉ B_bad := (hBbad_cl.notMem_iff_infDist_pos hBbad_ne).mpr
        (lt_of_lt_of_le hδs0 hu.2)
      exact hnb (Or.inr ⟨(u,v),⟨⟨hu.1,hv⟩,hKe⟩,rfl⟩)
    · rcases Set.mem_iUnion.mp hKt with ⟨j, hj⟩
      by_cases hb : u ∈ Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l)
      · have hΦz : Φ.toEquiv (euc2ProdToEuc4 (u, v)) =
            euc2ProdToEuc4 (euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
          have hs := hΦ_snd (euc2ProdToEuc4 (u, v))
          have hsv : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v :=
            congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))
          rw [hsv] at hs
          ext i; fin_cases i
          · rfl
          · rfl
          · exact congrArg (fun w : Euc 2 => w 0) hs
          · exact congrArg (fun w : Euc 2 => w 1) hs
        have hb' : euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈
            Metric.ball (ownProbe.x₀ l).1 (3 * ownProbe.δ₀ l) := by
          by_contra hnot
          have hfix : Φ.toEquiv (Φ.toEquiv (euc2ProdToEuc4 (u, v))) = Φ.toEquiv (euc2ProdToEuc4 (u, v)) := by
            rw [hΦz]; exact hΦ_out _ _ fun h => hnot h.1
          have hfeq : euc4FstCLM (Φ.toEquiv (euc2ProdToEuc4 (u, v))) = u := by
            rw [Φ.toEquiv.injective hfix]
            exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, v))
          rw [hfeq] at hnot
          exact hnot hb
        have hi := hBall_in _ hb'
        change F (Φ.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _ at hj; rw [hΦz] at hj
        exact cdx24P2_base_open_disj_torus S1 l hi.1 (fun m => by linarith [hi.2 m, ownProbe.hδ₀_pos l])
          ⟨v, hv⟩ j hj
      · have hfix : F_str (euc2ProdToEuc4 (u, v)) = F (euc2ProdToEuc4 (u, v)) := by
          dsimp only [F_str, Function.comp_apply]; rw [hΦ_out u v fun h => hb h.1]
        rw [hfix] at hj
        have hs := hAin_strict u hu
        exact cdx24P2_base_open_disj_torus S1 l hs.1 hs.2.1 ⟨v, hv⟩ j hj
  have hSph_miss_rim : Disjoint (Set.range sph_l.sphere.core)
      (F_str '' (euc2ProdToEuc4 '' ((A_ret \ A_in) ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
    rw [Set.disjoint_left]; rintro _ hS ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, hunot⟩, hv⟩, rfl⟩, hEq⟩
    have hlt : Metric.infDist u B_bad < δ_s := by
      by_contra hge; push Not at hge; exact hunot ⟨huA, hge⟩
    obtain ⟨ub, hub, hdu⟩ := hBbad_cpt.exists_infDist_eq_dist hBbad_ne u
    exact (hrb_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (ub, v), ⟨(ub, v), ⟨hub, hv⟩, rfl⟩,
       (s24c_euc2Prod_dist_le u v ub v).trans_lt (by
        have hδrb : δ_s ≤ r_b / 2 := min_le_left _ _
        rw [dist_self, add_zero, ← hdu]; linarith)⟩)).2 (hEq ▸ hS)
  -- Transversality of `u ↦ F_str (u, 0)` with `sph_l.sphere` at `x_hit_str` via chain rule through `φ₀`.
  have hHit_tr_raw : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney l))
      (sphereLocalCoreMap4D sph_l.sphere swarmContractionHitPole)
      sph_l.x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) := by
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mp sph_l.hit_transv
    rw [discCoreMap4D_eq_core _ sph_l.x_hit, ← sph_l.hit_eq]
    change sph_l.sphere.core swarmContractionHitPole =
      sph_l.sphere.extMap (sphereLocalParam4D _ (sphereLocalCoord4D _), 0)
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact (sph_l.sphere.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have hHit_tr_str : IsManifoldTransverseAt 4 (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D sph_l.sphere swarmContractionHitPole)
      x_hit_str (sphereLocalCoord4D swarmContractionHitPole) := fun hmeet => by
    have hφ₀_cd : ContDiff ℝ ∞ φ₀ :=
      euc4FstCLM.contDiff.comp (Φ.contDiff_toFun.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    have hφ₀i_cd : ContDiff ℝ ∞ φ₀i :=
      euc4FstCLM.contDiff.comp (Φ.contDiff_invFun.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)))
    have hφ₀_surj : Function.Surjective (fderiv ℝ φ₀ x_hit_str) := by
      have hc := fderiv_comp (φ₀ x_hit_str)
        (hφ₀_cd.differentiable (by simp) (φ₀i (φ₀ x_hit_str)))
        (hφ₀i_cd.differentiable (by simp) (φ₀ x_hit_str))
      rw [show φ₀ ∘ φ₀i = id from funext hφ₀_right, fderiv_id, hφ₀_left] at hc
      exact fun y => ⟨fderiv ℝ φ₀i (φ₀ x_hit_str) y, by
        simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L y) hc).symm⟩
    have hev : (fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 x_hit_str]
        discCoreMap4D (Qv.Q.S.whitney l) ∘ φ₀ := by
      have hnb : ∀ᶠ u in 𝓝 x_hit_str, φ₀ u ∈ OpenD2 :=
        hφ₀_cd.continuous.continuousAt (Metric.isOpen_ball.mem_nhds (by
          rw [hφ₀_right]; exact sph_l.x_hit_open))
      filter_upwards [hnb] with u hu
      change F (Φ.toEquiv (euc2ProdToEuc4 (u, 0))) = discCoreMap4D (Qv.Q.S.whitney l) (φ₀ u)
      rw [hΦ_z0 u, discCoreMap4D_eq_core _ ⟨φ₀ u, Metric.ball_subset_closedBall hu⟩]
      exact s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨φ₀ u, Metric.ball_subset_closedBall hu⟩
    have hraw_eq : discCoreMap4D (Qv.Q.S.whitney l) sph_l.x_hit.1 =
        F_str (euc2ProdToEuc4 (x_hit_str, 0)) := by
      rw [discCoreMap4D_eq_core _ sph_l.x_hit, ← sph_l.hit_eq, hHit_str_eq]
    have hsp := hHit_tr_raw (hraw_eq.trans hmeet)
    have hW_diff : DifferentiableAt ℝ
        (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) ∘ discCoreMap4D (Qv.Q.S.whitney l))
        (φ₀ x_hit_str) := by
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))))
          (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0)))).source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      have hW_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney l)) :=
        (Qv.Q.S.whitney l).contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      exact (contMDiffAt_iff_contDiffAt.mp
        ((he_on.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (by rw [hφ₀_right, hraw_eq]; exact mem_chart_source _ _))).comp _ hW_cd.contMDiffAt)).differentiableAt (by simp)
    have hrng : LinearMap.range
        (fderiv ℝ (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) ∘
          fun u : Euc 2 => F_str (euc2ProdToEuc4 (u, 0))) x_hit_str).toLinearMap =
      LinearMap.range
        (fderiv ℝ (chartAt Euc4 (F_str (euc2ProdToEuc4 (x_hit_str, 0))) ∘
          discCoreMap4D (Qv.Q.S.whitney l)) sph_l.x_hit.1).toLinearMap := by
      rw [(hev.fun_comp _).fderiv_eq]
      change LinearMap.range (fderiv ℝ ((chartAt Euc4 _ ∘ discCoreMap4D (Qv.Q.S.whitney l)) ∘ φ₀) x_hit_str).toLinearMap = _
      rw [fderiv_comp x_hit_str hW_diff (hφ₀_cd.differentiable (by simp) x_hit_str), hφ₀_right]
      ext v; constructor
      · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ φ₀ x_hit_str w, rfl⟩
      · rintro ⟨w, rfl⟩; obtain ⟨w', hw'⟩ := hφ₀_surj w; exact ⟨w', by rw [← hw']; rfl⟩
    change LinearMap.range _ ⊔ LinearMap.range _ = ⊤
    dsimp only
    rw [hrng, ← hraw_eq]; exact hsp
  have hHit_uniq : ∀ (y : SphereS2) (u : Euc 2), u ∈ A_ret →
      sph_l.sphere.core y = F_str (euc2ProdToEuc4 (u, 0)) → y = swarmContractionHitPole := by
    intro y u hu hEq
    have hΦu : Φ.toEquiv (euc2ProdToEuc4 (u, 0)) ∈ K_ret := by
      have hΦK : Φ.toEquiv '' K_ret = K_ret := hΦ_Kret
      rw [← hΦK]; exact ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, mem_closedBall_self zero_le_one⟩, rfl⟩, rfl⟩
    have hφu_1 : ‖φ₀ u‖ ≤ 1 := by
      rcases hΦu with ⟨⟨u', _⟩, ⟨hu', _⟩, hzu⟩
      have : φ₀ u = u' := by
        dsimp only [φ₀]; rw [← hzu]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
      exact this ▸ hu'.1
    refine sph_l.hit_unique y ⟨⟨φ₀ u, mem_closedBall_zero_iff.mpr hφu_1⟩, ?_⟩
    rw [hEq]; change (Qv.Q.S.whitney l).core _ = F (Φ.toEquiv (euc2ProdToEuc4 (u, 0)))
    rw [hΦ_z0 u]
    exact (s32c_baseF_zero_eq_whitney_core Qv hLift S1 l ⟨φ₀ u, mem_closedBall_zero_iff.mpr hφu_1⟩).symm
  obtain ⟨ε_hit, hεhit0, hDhit⟩ :=
    s24c_chart_hit_meridian_cap_trim hUFstr_open hFstr_cd hFstr_bij hAret_cpt hAin_cpt hAin_sub
      hKret_UF hKret_inj sph_l.sphere swarmContractionHitPole x_hit_str
      (hAin_int x_hit_str ⟨hxstr_open.1.le, fun j => (hxstr_open.2 j).le⟩ (by
        have hle : Metric.infDist (α t_m) B_bad ≤ Metric.infDist (α 1) B_bad := ht_m (Set.mem_univ (1 : unitInterval))
        rw [hα1_str] at hle
        have hδle : δ_s ≤ Metric.infDist (α t_m) B_bad / 2 := min_le_right _ _
        linarith))
      hHit_str_eq hHit_uniq hHit_tr_str (hK_cl.union hKtor_cl) hU_open
      (Disjoint.union_right hSph_avoid hSph_disj_Ktor) hSph_shell hAin_avoid
      (Set.Subset.trans (Set.image_mono (Set.image_mono (Set.prod_mono_left hAin_sub)))
        (hFstr_ret.symm ▸ hRet_shell))
      hSph_miss_rim
  have hα_in_Ain : ∀ t : unitInterval, α t ∈ A_in := fun t =>
    ⟨⟨(hα_pos t).1.le, fun j => ((hα_pos t).2.1 j).le⟩, by
      have hle : Metric.infDist (α t_m) B_bad ≤ Metric.infDist (α t) B_bad := ht_m (Set.mem_univ t)
      have hδle : δ_s ≤ Metric.infDist (α t_m) B_bad / 2 := min_le_right _ _
      linarith⟩
  obtain ⟨ε₀, hε₀0, hD₀⟩ :=
    s24c_chart_slide_meridian_cap hUFstr_open hFstr_cd hFstr_bij hAret_cpt hKret_UF hKret_inj
      α (fun t => hAin_sub (hα_in_Ain t)) (hK_cl.union hKtor_cl) hU_open
      (fun t v => Set.disjoint_left.mp hAin_avoid ⟨_, ⟨(α t, v.1), ⟨hα_in_Ain t, v.2⟩, rfl⟩, rfl⟩)
      (fun t v => hRet_shell (hFstr_ret ▸ ⟨_, ⟨(α t, v.1), ⟨hAin_sub (hα_in_Ain t), v.2⟩, rfl⟩, rfl⟩))
      hεhit0 (fun ε hε0 hεle => by
        obtain ⟨D, hb, hd, hs⟩ := hDhit ε hε0 hεle
        exact ⟨D, fun z => by rw [hb z, hα1_str], hd, hs⟩)
  refine ⟨ε₀, hε₀0, fun ε hε0 hεle => ?_⟩
  obtain ⟨D, hb, hd, hs⟩ := hD₀ ε hε0 hεle
  refine ⟨D, fun z => by rw [hb z, hα0]; rfl, ?_, hs⟩
  refine hd.mono_right ?_
  rintro x (hKe | hS1)
  · exact Or.inl (Or.inl hKe)
  · rw [S1.stage1_thickening_eq l] at hS1
    rcases hS1 with hRet | hKt
    · exact Or.inr (hFstr_ret.symm ▸ hRet)
    · exact Or.inl (Or.inr hKt)

end
#print axioms cdx24P2_base_meridian_of_safe_path
end Poincare4DModern.Core
