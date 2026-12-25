import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPosCover4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4C-2b: Local Regular-Interior Framed Discs (`OAI_SwarmP1BDirect_Step2_GenPosPatch4D`)

Constructs local `CInfFramedDisc` patches at arbitrary regular-interior points of embedded OAI
`FramedSurface`s (`p1bStep2_regularInterior_local_framedDisc`) avoiding any prescribed closed set
`K_avoid`, covering an open neighborhood in `Φ_emb '' S.image`, and preserving nonzero transverse
intersection sign — ready to be passed as target discs `E j` to
`p1bStep2_disc_eliminate_bad_self_dp_rel_collar`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section GenPosPatch

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: builds a globally smooth embedded `CInfFramedDisc` inside a local 4D chart `(F, W, inv)`
around `(u₀, 0)` avoiding closed sets `K_obs` and `K_avoid`. -/
private lemma p1bStep2_local_framedDisc_of_chart
    {K_obs K_avoid : Set M} (hK_obs : IsClosed K_obs) (hK_avoid : IsClosed K_avoid)
    {F : Euc4 → M} {W : Set Euc4} {inv : M → Euc4}
    {u₀ : Euc2} {ρ r_norm : ℝ} (hρ : 0 < ρ) (hrn : 0 < r_norm)
    (hW_o : IsOpen W) (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hBox : ∀ u ∈ Metric.closedBall u₀ ρ, ∀ w : Euc2, ‖w‖ < r_norm → euc2ProdToEuc4 (u, w) ∈ W)
    (hpt_obs : F (euc2ProdToEuc4 (u₀, 0)) ∉ K_obs)
    (hpt_av : F (euc2ProdToEuc4 (u₀, 0)) ∉ K_avoid) :
    ∃ (b_x : FramedDiskBoundary M K_obs) (E_x : CInfFramedDisc b_x) (δ : ℝ),
      0 < δ ∧ 2 * δ < ρ ∧ 2 * δ < r_norm ∧
      E_x.core ⟨0, mem_closedBall_self zero_le_one⟩ = F (euc2ProdToEuc4 (u₀, 0)) ∧
      Injective E_x.core ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (E_x.extMap (handleToEuc4 p)) ∘ E_x.extMap) (handleToEuc4 p))) ∧
      (∀ z : Euc4, E_x.extMap z =
        F (euc2ProdToEuc4 (p1bStep2_euc2BallDiffeo u₀ (2 * δ) (euc4ToEuc2Prod z).1,
          p1bStep2_euc2BallDiffeo 0 (2 * δ) (euc4ToEuc2Prod z).2))) ∧
      Disjoint (range E_x.framing) K_avoid := by
  have hmemW : euc2ProdToEuc4 (u₀, 0) ∈ W := hBox u₀ (mem_closedBall_self hρ.le) 0 (by simpa using hrn)
  have hF_at : ContinuousAt F (euc2ProdToEuc4 (u₀, 0)) :=
    hF_cd.continuousOn.continuousAt (hW_o.mem_nhds hmemW)
  have hOpen_av : IsOpen (K_obs ∪ K_avoid)ᶜ := (hK_obs.union hK_avoid).isOpen_compl
  have hpt_in : F (euc2ProdToEuc4 (u₀, 0)) ∈ (K_obs ∪ K_avoid)ᶜ := fun h => h.elim hpt_obs hpt_av
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.mem_nhds_iff.mp (hF_at.preimage_mem_nhds (hOpen_av.mem_nhds hpt_in))
  let δ : ℝ := min (ρ / 4) (min (r_norm / 4) (η₀ / 8))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h2δ_pos : 0 < 2 * δ := by positivity
  have h2δ_ρ : 2 * δ < ρ := by have : δ ≤ ρ / 4 := min_le_left _ _; linarith
  have h2δ_rn : 2 * δ < r_norm := by have : δ ≤ r_norm / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h4δ_η : 4 * δ < η₀ := by have : δ ≤ η₀ / 8 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let φ₁ : Euc2 → Euc2 := p1bStep2_euc2BallDiffeo u₀ (2 * δ)
  let φ₂ : Euc2 → Euc2 := p1bStep2_euc2BallDiffeo 0 (2 * δ)
  let ψ₄ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (φ₁ (euc4ToEuc2Prod z).1, φ₂ (euc4ToEuc2Prod z).2)
  have hψ₄_cd : ContDiff ℝ ∞ ψ₄ :=
    contDiff_euc2ProdToEuc4.comp
      (((p1bStep2_euc2BallDiffeo_contDiff u₀ (2 * δ)).comp euc4FstCLM.contDiff).prodMk
       ((p1bStep2_euc2BallDiffeo_contDiff 0 (2 * δ)).comp euc4SndCLM.contDiff))
  have hψ₄_W : ∀ z : Euc4, ψ₄ z ∈ W := fun z => by
    have h1 := p1bStep2_euc2BallDiffeo_mem_ball u₀ h2δ_pos (euc4ToEuc2Prod z).1
    have h2 := p1bStep2_euc2BallDiffeo_mem_ball (0 : Euc2) h2δ_pos (euc4ToEuc2Prod z).2
    refine hBox _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball h2δ_ρ.le h1)) _ ?_
    exact (mem_ball_zero_iff.mp h2).trans h2δ_rn
  have hψ₄_near : ∀ z : Euc4, ψ₄ z ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) η₀ := fun z => by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖φ₁ (euc4ToEuc2Prod z).1 - u₀‖ < 2 * δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using p1bStep2_euc2BallDiffeo_mem_ball u₀ h2δ_pos (euc4ToEuc2Prod z).1
    have h2 : ‖φ₂ (euc4ToEuc2Prod z).2 - 0‖ < 2 * δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using p1bStep2_euc2BallDiffeo_mem_ball (0 : Euc2) h2δ_pos (euc4ToEuc2Prod z).2
    exact (norm_euc2ProdToEuc4_sub_le _ _ _ _).trans_lt (by linarith)
  have hψ₄_inj : Injective ψ₄ := fun z₁ z₂ hEq => by
    have h12 := congrArg euc4ToEuc2Prod hEq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h12
    have ha := p1bStep2_euc2BallDiffeo_injective u₀ h2δ_pos (congrArg Prod.fst h12)
    have hb := p1bStep2_euc2BallDiffeo_injective 0 h2δ_pos (congrArg Prod.snd h12)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext ha hb]
  have hψ₄_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ ψ₄ z) := fun z => by
    let ψ₄_inv : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 (p1bStep2_euc2BallDiffeoInv u₀ (2 * δ) (euc4ToEuc2Prod q).1,
        p1bStep2_euc2BallDiffeoInv 0 (2 * δ) (euc4ToEuc2Prod q).2)
    have hleft4 : ∀ z' : Euc4, ψ₄_inv (ψ₄ z') = z' := fun z' => by
      dsimp [ψ₄_inv, ψ₄]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        p1bStep2_euc2BallDiffeo_left_inv u₀ h2δ_pos,
        p1bStep2_euc2BallDiffeo_left_inv 0 h2δ_pos,
        euc2ProdToEuc4_euc4ToEuc2Prod]
    have hinv_diff : DifferentiableAt ℝ ψ₄_inv (ψ₄ z) := by
      have hsub1 : 0 < (2 * δ) ^ 2 - ‖φ₁ (euc4ToEuc2Prod z).1 - u₀‖ ^ 2 := by
        have hlt : ‖φ₁ (euc4ToEuc2Prod z).1 - u₀‖ < 2 * δ := by
          simpa [Metric.mem_ball, dist_eq_norm] using p1bStep2_euc2BallDiffeo_mem_ball u₀ h2δ_pos (euc4ToEuc2Prod z).1
        nlinarith [norm_nonneg (φ₁ (euc4ToEuc2Prod z).1 - u₀)]
      have hsub2 : 0 < (2 * δ) ^ 2 - ‖φ₂ (euc4ToEuc2Prod z).2 - 0‖ ^ 2 := by
        have hlt : ‖φ₂ (euc4ToEuc2Prod z).2 - 0‖ < 2 * δ := by
          simpa [Metric.mem_ball, dist_eq_norm] using p1bStep2_euc2BallDiffeo_mem_ball (0 : Euc2) h2δ_pos (euc4ToEuc2Prod z).2
        nlinarith [norm_nonneg (φ₂ (euc4ToEuc2Prod z).2 - 0)]
      have hcd_inv (c : Euc2) (w : Euc2) (hpos : 0 < (2 * δ) ^ 2 - ‖w - c‖ ^ 2) :
          ContDiffAt ℝ ∞ (p1bStep2_euc2BallDiffeoInv c (2 * δ)) w := by
        have h1 : ContDiffAt ℝ ∞ (fun x : Euc2 => (2 * δ) ^ 2 - ‖x - c‖ ^ 2) w :=
          contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
        exact (contDiffAt_const.div ((Real.contDiffAt_sqrt hpos.ne').comp w h1)
          (Real.sqrt_pos.mpr hpos).ne').smul (contDiffAt_id.sub contDiffAt_const)
      have hf1 : euc4FstCLM (ψ₄ z) = φ₁ (euc4ToEuc2Prod z).1 := by
        change (euc4ToEuc2Prod (ψ₄ z)).1 = _; simp [ψ₄]
      have hf2 : euc4SndCLM (ψ₄ z) = φ₂ (euc4ToEuc2Prod z).2 := by
        change (euc4ToEuc2Prod (ψ₄ z)).2 = _; simp [ψ₄]
      have ha : ContDiffAt ℝ ∞ (fun q : Euc4 => p1bStep2_euc2BallDiffeoInv u₀ (2 * δ) (euc4ToEuc2Prod q).1) (ψ₄ z) :=
        ContDiffAt.comp (g := p1bStep2_euc2BallDiffeoInv u₀ (2 * δ)) (f := euc4FstCLM) (ψ₄ z)
          (hf1.symm ▸ hcd_inv u₀ _ hsub1) euc4FstCLM.contDiff.contDiffAt
      have hb : ContDiffAt ℝ ∞ (fun q : Euc4 => p1bStep2_euc2BallDiffeoInv 0 (2 * δ) (euc4ToEuc2Prod q).2) (ψ₄ z) :=
        ContDiffAt.comp (g := p1bStep2_euc2BallDiffeoInv 0 (2 * δ)) (f := euc4SndCLM) (ψ₄ z)
          (hf2.symm ▸ hcd_inv 0 _ hsub2) euc4SndCLM.contDiff.contDiffAt
      exact (contDiff_euc2ProdToEuc4.contDiffAt.comp (ψ₄ z) (ha.prodMk hb)).differentiableAt (by simp)
    have hcomp := hinv_diff.hasFDerivAt.comp z (hψ₄_cd.differentiable (by simp) z).hasFDerivAt
    have hEq_id : ψ₄_inv ∘ ψ₄ = id := funext hleft4
    rw [hEq_id] at hcomp
    have hclm := hcomp.unique (hasFDerivAt_id z)
    have hinj : Injective (fderiv ℝ ψ₄ z).toLinearMap := fun x y hxy => by
      have h1 : fderiv ℝ ψ₄_inv (ψ₄ z) (fderiv ℝ ψ₄ z x) = x := congrArg (fun L => L x) hclm
      have h2 : fderiv ℝ ψ₄_inv (ψ₄ z) (fderiv ℝ ψ₄ z y) = y := congrArg (fun L => L y) hclm
      rw [← h1, ← h2]; exact congrArg (fderiv ℝ ψ₄_inv (ψ₄ z)) hxy
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let E_ext : Euc4 → M := F ∘ ψ₄
  have hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_ext := fun z =>
    (hF_cd.contMDiffAt (hW_o.mem_nhds (hψ₄_W z))).comp z hψ₄_cd.contDiffAt.contMDiffAt
  have hE_inj : Injective E_ext := fun z₁ z₂ hEq =>
    hψ₄_inj (by rw [← hleft _ (hψ₄_W z₁), ← hleft _ (hψ₄_W z₂)]; exact congrArg inv hEq)
  have hE_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (chartAt Euc4 (E_ext z) ∘ E_ext) z) := fun z => by
    have hF_at := hF_cd.contMDiffAt (hW_o.mem_nhds (hψ₄_W z))
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F (ψ₄ z))) (F (ψ₄ z)) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hch_at.comp (ψ₄ z) hF_at)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hder.comp z (hψ₄_cd.differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F (ψ₄ z)) ∘ F) ∘ ψ₄) z)
    rw [hcomp.fderiv]
    exact (p1bStep2_bijective_fderiv_of_open_diffeo hW_o hFW_o hF_cd hinv_cd hleft (hψ₄_W z)).comp (hψ₄_bij z)
  have hE_av : ∀ z : Euc4, E_ext z ∉ K_obs ∧ E_ext z ∉ K_avoid := fun z => by
    have hm : F (ψ₄ z) ∈ (K_obs ∪ K_avoid)ᶜ := hη₀_sub (hψ₄_near z)
    exact ⟨fun h => hm (Or.inl h), fun h => hm (Or.inr h)⟩
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b_x : FramedDiskBoundary M K_obs :=
    { map := fun p => E_ext (handleToEuc4 p.1)
      isEmbedding := ((hE_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
        (fun p q hEq => Subtype.ext (isEmbedding_handleToEuc4.injective (hE_inj hEq)))).isEmbedding
      disjoint_obstacle := disjoint_left.mpr fun _ ⟨p, hp⟩ hk => by subst hp; exact (hE_av _).1 hk }
  let E_x : CInfFramedDisc b_x := cinfFramedDisc_of_global_smooth_l4 b_x E_ext hE_cd (fun _ => rfl)
    (disjoint_left.mpr fun _ ⟨z, _, hz⟩ hk => by subst hz; exact (hE_av z).1 hk) (fun p => hE_bij (handleToEuc4 p))
  refine ⟨b_x, E_x, δ, hδ_pos, h2δ_ρ, h2δ_rn, ?_, ?_, fun p => hE_bij (handleToEuc4 p), fun z => rfl,
    disjoint_left.mpr fun _ ⟨p, hp⟩ hav => by subst hp; exact (hE_av (handleToEuc4 p)).2 hav⟩
  · rw [← discCoreMap4D_eq_core E_x]
    change F (ψ₄ (euc2ProdToEuc4 (0, 0))) = F (euc2ProdToEuc4 (u₀, 0))
    simp [ψ₄, φ₁, φ₂, p1bStep2_euc2BallDiffeo_zero]
  · intro u v hEq
    rw [← discCoreMap4D_eq_core E_x, ← discCoreMap4D_eq_core E_x] at hEq
    have h4 := hE_inj hEq
    exact Subtype.ext (by simpa using congrArg (fun z => (euc4ToEuc2Prod z).1) h4)

/-- **Local `CInfFramedDisc` Patch at a Regular-Interior Surface Point (`p1bStep2_regularInterior_local_framedDisc`)**:
Given an embedded `FramedSurface` `S`, `x₀ ∈ S.sites.regularInterior`, and closed sets `K_obs`,
`K_avoid` disjoint from `Φ_emb (S.parametrization x₀)`, builds a local `CInfFramedDisc b_x` embedded
inside `Φ_emb '' S.image` covering an open neighborhood of `Φ_emb (S.parametrization x₀)` in
`Φ_emb '' S.image`, avoiding `K_avoid`, and preserving nonzero transverse sign with any smooth `α`! -/
theorem p1bStep2_regularInterior_local_framedDisc
    (orient : SmoothOrientation4D M)
    {K_obs K_avoid : Set M} (hK_obs : IsClosed K_obs) (hK_avoid : IsClosed K_avoid)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {x₀ : S.sites.ambientSurface} (hx₀ : x₀ ∈ S.sites.regularInterior)
    (hpt_obs : Φ_emb (S.parametrization x₀) ∉ K_obs)
    (hpt_av : Φ_emb (S.parametrization x₀) ∉ K_avoid) :
    ∃ (b_x : FramedDiskBoundary M K_obs) (E_x : CInfFramedDisc b_x) (U_x : Set M),
      IsOpen U_x ∧ Φ_emb (S.parametrization x₀) ∈ U_x ∧
      E_x.core ⟨0, mem_closedBall_self zero_le_one⟩ = Φ_emb (S.parametrization x₀) ∧
      Injective E_x.core ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (E_x.extMap (handleToEuc4 p)) ∘ E_x.extMap) (handleToEuc4 p))) ∧
      range E_x.core ⊆ Φ_emb '' (S.parametrization '' S.sites.regularInterior) ∧
      U_x ∩ Φ_emb '' S.image ⊆ E_x.core '' {v : ClosedD2 | v.1 ∈ OpenD2} ∧
      Disjoint (range E_x.framing) K_avoid ∧
      (∀ (α : Euc2 → M) (u : Euc2) (v : ClosedD2),
        α u = E_x.core v →
        ∀ x_v ∈ S.sites.regularInterior, Φ_emb (S.parametrization x_v) = E_x.core v →
          (manifoldTransverseSign4D orient α (discCoreMap4D E_x) u v.1 ≠ 0 ↔
            p1bStep2_surfaceOrientedSign4D orient S Φ_emb α u x_v ≠ 0)) := by
  classical
  rcases S.sites.mem_surface_iff.mp hx₀.1.1 with ⟨z₀, hz₀_pd, rfl⟩ | ⟨p, hp, t₀, ht₀_pt, rfl⟩
  · -- Case 1: Planar point `z₀ ∈ S.sites.puncturedDisk`, `‖z₀‖ < 1`.
    have hz₀_src : z₀ ∈ S.sites.planeChartSource := S.sites.puncturedDisk_subset_chart hz₀_pd
    have hz₀_lt1 : ‖z₀‖ < 1 := (S.sites.planeInclusion_regularInterior hz₀_src).mp hx₀
    let u₀ : Euc2 := complexToEuc2CLE_A8 z₀
    have hu₀_in : u₀ ∈ {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource ∧ ‖u‖ < 1} := by
      refine ⟨by simpa [u₀] using hz₀_src, ?_⟩
      simpa [u₀, complexToEuc2CLE_A8_norm] using hz₀_lt1
    have hO_pl : IsOpen {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource ∧ ‖u‖ < 1} :=
      (S.sites.open_planeChartSource.preimage complexToEuc2CLE_A8.symm.continuous).inter
        (isOpen_lt continuous_norm continuous_const)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO_pl u₀ hu₀_in
    have hKpl_sub : Metric.closedBall u₀ (ρ / 2) ⊆
        {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource ∧ ‖u‖ < 1} :=
      (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hρ_sub
    obtain ⟨W, inv, r_norm, hrn_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_img, hBox⟩ :=
      p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
        (isCompact_closedBall u₀ (ρ / 2)) (fun u hu => (hKpl_sub hu).1) (fun u hu => (hKpl_sub hu).2.le)
    have hpt_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u₀, 0)) =
        Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) := by
      simp [p1bStep2_planeChartMap, u₀, HandleSites.thickenedBase, FramedSurface.parametrization]
    obtain ⟨b_x, E_x, δ, hδ_pos, h2δ_ρ, h2δ_rn, hCore0, hCoreInj, hE_bij, hExt, hDisj⟩ :=
      p1bStep2_local_framedDisc_of_chart hK_obs hK_avoid (half_pos hρ_pos) hrn_pos
        hW_o hFW_o hF_cd hinv_cd hleft hBox (hpt_eq.symm ▸ hpt_obs) (hpt_eq.symm ▸ hpt_av)
    let U_e : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball u₀ δ ×ˢ Metric.ball (0 : Euc2) δ)
    have hUe_open : IsOpen U_e := by
      have hEq : U_e = euc4ToEuc2Prod ⁻¹' (Metric.ball u₀ δ ×ˢ Metric.ball (0 : Euc2) δ) := by
        ext z; constructor
        · rintro ⟨p, hp, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hp
        · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]; exact (isOpen_ball.prod isOpen_ball).preimage continuous_euc4ToEuc2Prod
    have hUe_W : U_e ⊆ W := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact hBox u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu)) w
        ((mem_ball_zero_iff.mp hw).trans (by linarith))
    let U_x : Set M := p1bStep2_planeChartMap S Φ_emb '' U_e
    have hUx_open : IsOpen U_x := by
      have hEq : U_x = (p1bStep2_planeChartMap S Φ_emb '' W) ∩ inv ⁻¹' U_e := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨mem_image_of_mem _ (hUe_W hz), by simpa [hleft z (hUe_W hz)] using hz⟩
        · rintro ⟨hyFW, hyU⟩; exact ⟨inv y, hyU, hright y hyFW⟩
      rw [hEq]; exact hinv_cd.continuousOn.isOpen_inter_preimage hFW_o hUe_open
    refine ⟨b_x, E_x, U_x, hUx_open,
      ⟨euc2ProdToEuc4 (u₀, 0), ⟨(u₀, 0), ⟨mem_ball_self hδ_pos, mem_ball_self hδ_pos⟩, rfl⟩, hpt_eq⟩,
      hCore0.trans hpt_eq, hCoreInj, hE_bij, ?_, ?_, hDisj, ?_⟩
    · rintro _ ⟨v, rfl⟩
      have hmem : p1bStep2_euc2BallDiffeo u₀ (2 * δ) v.1 ∈ Metric.closedBall u₀ (ρ / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball h2δ_ρ.le
          (p1bStep2_euc2BallDiffeo_mem_ball u₀ (by positivity) v.1))
      have hsrc := (hKpl_sub hmem).1
      have hlt : ‖complexToEuc2CLE_A8.symm (p1bStep2_euc2BallDiffeo u₀ (2 * δ) v.1)‖ < 1 := by
        rw [complexToEuc2CLE_A8_symm_norm]; exact (hKpl_sub hmem).2
      refine ⟨S.parametrization (S.sites.planeInclusion (complexToEuc2CLE_A8.symm (p1bStep2_euc2BallDiffeo u₀ (2 * δ) v.1))),
        mem_image_of_mem _ ((S.sites.planeInclusion_regularInterior hsrc).mpr hlt), ?_⟩
      rw [← discCoreMap4D_eq_core E_x, discCoreMap4D, hExt]
      simp [p1bStep2_planeChartMap, p1bStep2_euc2BallDiffeo_zero,
        HandleSites.thickenedBase, FramedSurface.parametrization]
    · rintro y ⟨⟨z, hzUe, rfl⟩, hyImg⟩
      obtain ⟨h2_zero, _⟩ := hF_img z (hUe_W hzUe) hyImg
      obtain ⟨⟨u, w⟩, ⟨hu, _⟩, rfl⟩ := hzUe
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h2_zero; dsimp at h2_zero; subst h2_zero
      obtain ⟨v, hv_open, hveq⟩ := p1bStep2_euc2BallDiffeo_halfBall_sub_openD2 u₀ (by positivity : 0 < 2 * δ)
        (by simpa [show (2 * δ) / 2 = δ by ring] using hu)
      refine ⟨⟨v, Metric.ball_subset_closedBall hv_open⟩, hv_open, ?_⟩
      rw [← discCoreMap4D_eq_core E_x, discCoreMap4D, hExt]
      simp [p1bStep2_euc2BallDiffeo_zero, hveq]
    · intro α u v hEq x_v hx_v_reg hx_v_eq
      let u_v := p1bStep2_euc2BallDiffeo u₀ (2 * δ) v.1
      have hmem : u_v ∈ Metric.closedBall u₀ (ρ / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball h2δ_ρ.le
          (p1bStep2_euc2BallDiffeo_mem_ball u₀ (by positivity) v.1))
      have hsrc := (hKpl_sub hmem).1
      have hlt : ‖complexToEuc2CLE_A8.symm u_v‖ < 1 := by rw [complexToEuc2CLE_A8_symm_norm]; exact (hKpl_sub hmem).2
      have hEv : E_x.core v = Φ_emb (S.parametrization (S.sites.planeInclusion (complexToEuc2CLE_A8.symm u_v))) := by
        rw [← discCoreMap4D_eq_core E_x, discCoreMap4D, hExt]
        simp [u_v, p1bStep2_planeChartMap, p1bStep2_euc2BallDiffeo_zero,
          HandleSites.thickenedBase, FramedSurface.parametrization]
      have hxv_eq : x_v = S.sites.planeInclusion (complexToEuc2CLE_A8.symm u_v) := by
        have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ hx_v_reg.1.1))
          (hImg_sub (mem_image_of_mem _ ((S.sites.planeInclusion_regularInterior hsrc).mpr hlt).1.1))
          (hx_v_eq.trans hEv)
        exact S.embeddingOn_parametrization.injOn hx_v_reg.1.1
          ((S.sites.planeInclusion_regularInterior hsrc).mpr hlt).1.1 h1
      subst hxv_eq
      rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb α u hsrc,
        complexToEuc2CLE_A8.apply_symm_apply]
      let F_pl : Euc2 → M := fun w => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (w, 0))
      have hcore_eq : discCoreMap4D E_x = F_pl ∘ p1bStep2_euc2BallDiffeo u₀ (2 * δ) := by
        funext w; change E_x.extMap (euc2ProdToEuc4 (w, 0)) = _; rw [hExt]; simp [F_pl, p1bStep2_euc2BallDiffeo_zero]
      have hEq_F : α u = F_pl u_v := hEq.trans (by rw [← discCoreMap4D_eq_core, hcore_eq]; rfl)
      have hEq_Fc : α u = (F_pl ∘ p1bStep2_euc2BallDiffeo u₀ (2 * δ)) v.1 := hEq_F
      have hFpl_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F_pl u_v :=
        ContMDiffAt.comp (g := p1bStep2_planeChartMap S Φ_emb) (f := fun w : Euc2 => euc2ProdToEuc4 (w, 0)) u_v
          (hF_cd.contMDiffAt (hW_o.mem_nhds (hBox u_v hmem 0 (by simpa using hrn_pos))))
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt
      have hFpl_diff : DifferentiableAt ℝ (chartAt Euc4 (F_pl u_v) ∘ F_pl) u_v :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp u_v hFpl_cd)).differentiableAt (by simp)
      have hφ_bij := p1bStep2_euc2BallDiffeo_bijective_fderiv u₀ (by positivity : 0 < 2 * δ) v.1
      have hdet_ne : LinearMap.det (fderiv ℝ (p1bStep2_euc2BallDiffeo u₀ (2 * δ)) v.1).toLinearMap ≠ 0 :=
        p1bStep2_cover_det_ne_zero_of_bijective hφ_bij
      rw [hcore_eq, ← manifoldTransverseSign4D_swap orient hEq_Fc,
        manifoldTransverseSign4D_comp_diffeo_left orient hFpl_diff
          ((p1bStep2_euc2BallDiffeo_contDiff u₀ (2 * δ)).differentiable (by simp) v.1) hdet_ne,
        manifoldTransverseSign4D_swap orient hEq_F]
      split_ifs <;> simp only [one_mul, neg_one_mul, ne_eq, neg_eq_zero] <;> rfl
  · -- Case 2: Torus point `S.sites.torusInclusion p t₀`, `t₀ ∈ puncturedTorus \ axes`.
    have ht₀_nax : t₀ ∉ axes := fun hax => hx₀.2 (mem_iUnion₂.mpr ⟨p, hp, t₀, hax, rfl⟩)
    obtain ⟨w₀, hw₀_sq, rfl⟩ := p1bStep2_torusParam_openUnitSquare_of_not_axes ht₀_nax
    have hw₀_dom : w₀ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) :=
      ⟨hw₀_sq, fun ⟨q, hq, hqEq⟩ => ht₀_pt ⟨q, closedBall_subset_ball (by norm_num) hq, by rw [← hqEq]; rfl⟩⟩
    let u₀ : Euc2 := complexToEuc2CLE_A8 w₀
    have hD_open : IsOpen (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :=
      ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)).sdiff
        ((isCompact_closedDisk _).image punctureDisk.continuous_parametrize).isClosed
    have hO_tor : IsOpen {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)} :=
      hD_open.preimage complexToEuc2CLE_A8.symm.continuous
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO_tor u₀ (by simpa [u₀] using hw₀_dom)
    have hKtor_sub : Metric.closedBall u₀ (ρ / 2) ⊆
        {u : Euc2 | complexToEuc2CLE_A8.symm u ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)} :=
      (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hρ_sub
    obtain ⟨W, inv, r_norm, hrn_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_img, hBox⟩ :=
      p1bStep2_framedSurface_torusChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
        (isCompact_closedBall u₀ (ρ / 2)) (fun u hu => hKtor_sub hu)
    have hpt_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u₀, 0)) =
        Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) := by
      simp [p1bStep2_torusChartMap, u₀, FramedSurface.parametrization]
    obtain ⟨b_x, E_x, δ, hδ_pos, h2δ_ρ, h2δ_rn, hCore0, hCoreInj, hE_bij, hExt, hDisj⟩ :=
      p1bStep2_local_framedDisc_of_chart hK_obs hK_avoid (half_pos hρ_pos) hrn_pos
        hW_o hFW_o hF_cd hinv_cd hleft hBox (hpt_eq.symm ▸ hpt_obs) (hpt_eq.symm ▸ hpt_av)
    let U_e : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball u₀ δ ×ˢ Metric.ball (0 : Euc2) δ)
    have hUe_open : IsOpen U_e := by
      have hEq : U_e = euc4ToEuc2Prod ⁻¹' (Metric.ball u₀ δ ×ˢ Metric.ball (0 : Euc2) δ) := by
        ext z; constructor
        · rintro ⟨q, hq, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hq
        · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]; exact (isOpen_ball.prod isOpen_ball).preimage continuous_euc4ToEuc2Prod
    have hUe_W : U_e ⊆ W := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact hBox u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu)) w
        ((mem_ball_zero_iff.mp hw).trans (by linarith))
    let U_x : Set M := p1bStep2_torusChartMap S Φ_emb p '' U_e
    have hUx_open : IsOpen U_x := by
      have hEq : U_x = (p1bStep2_torusChartMap S Φ_emb p '' W) ∩ inv ⁻¹' U_e := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨mem_image_of_mem _ (hUe_W hz), by simpa [hleft z (hUe_W hz)] using hz⟩
        · rintro ⟨hyFW, hyU⟩; exact ⟨inv y, hyU, hright y hyFW⟩
      rw [hEq]; exact hinv_cd.continuousOn.isOpen_inter_preimage hFW_o hUe_open
    have hD_src : ∀ w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        torusParam w ∈ torusChartSource := fun w hw => by
      rintro ⟨q, hq, hEq⟩
      have hqe := torusParam_eq_of_interior
        (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
        hw.1 hEq
      exact hw.2 ⟨q, hq, hqe⟩
    refine ⟨b_x, E_x, U_x, hUx_open,
      ⟨euc2ProdToEuc4 (u₀, 0), ⟨(u₀, 0), ⟨mem_ball_self hδ_pos, mem_ball_self hδ_pos⟩, rfl⟩, hpt_eq⟩,
      hCore0.trans hpt_eq, hCoreInj, hE_bij, ?_, ?_, hDisj, ?_⟩
    · rintro _ ⟨v, rfl⟩
      let u_v := p1bStep2_euc2BallDiffeo u₀ (2 * δ) v.1
      have hmem : u_v ∈ Metric.closedBall u₀ (ρ / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball h2δ_ρ.le
          (p1bStep2_euc2BallDiffeo_mem_ball u₀ (by positivity) v.1))
      have hdom := hKtor_sub hmem
      have hts := hD_src _ hdom
      have hnax : torusParam (complexToEuc2CLE_A8.symm u_v) ∉ axes := fun hax => by
        rcases torusParam_avoids_axes hdom.1 with ⟨h1, h2⟩; exact hax.elim h1 h2
      refine ⟨S.parametrization (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm u_v))),
        mem_image_of_mem _ ((S.sites.torusInclusion_regularInterior hp hts).mpr hnax), ?_⟩
      rw [← discCoreMap4D_eq_core E_x, discCoreMap4D, hExt]
      simp [u_v, p1bStep2_torusChartMap, p1bStep2_euc2BallDiffeo_zero, FramedSurface.parametrization]
    · rintro y ⟨⟨z, hzUe, rfl⟩, hyImg⟩
      have h2_zero := hF_img z (hUe_W hzUe) hyImg
      obtain ⟨⟨u, w⟩, ⟨hu, _⟩, rfl⟩ := hzUe
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h2_zero; dsimp at h2_zero; subst h2_zero
      obtain ⟨v, hv_open, hveq⟩ := p1bStep2_euc2BallDiffeo_halfBall_sub_openD2 u₀ (by positivity : 0 < 2 * δ)
        (by simpa [show (2 * δ) / 2 = δ by ring] using hu)
      refine ⟨⟨v, Metric.ball_subset_closedBall hv_open⟩, hv_open, ?_⟩
      rw [← discCoreMap4D_eq_core E_x, discCoreMap4D, hExt]
      simp [p1bStep2_euc2BallDiffeo_zero, hveq]
    · intro α u v hEq x_v hx_v_reg hx_v_eq
      let u_v := p1bStep2_euc2BallDiffeo u₀ (2 * δ) v.1
      have hmem : u_v ∈ Metric.closedBall u₀ (ρ / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball h2δ_ρ.le
          (p1bStep2_euc2BallDiffeo_mem_ball u₀ (by positivity) v.1))
      have hdom := hKtor_sub hmem
      have hts := hD_src _ hdom
      have hEv : E_x.core v = Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm u_v)))) := by
        rw [← discCoreMap4D_eq_core E_x, discCoreMap4D, hExt]
        simp [u_v, p1bStep2_torusChartMap, p1bStep2_euc2BallDiffeo_zero, FramedSurface.parametrization]
      have hxv_eq : x_v = S.sites.torusInclusion p (torusParam (complexToEuc2CLE_A8.symm u_v)) := by
        have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ hx_v_reg.1.1))
          (hImg_sub (mem_image_of_mem _ (S.sites.torusInclusion_mem_surface hp hts)))
          (hx_v_eq.trans hEv)
        exact S.embeddingOn_parametrization.injOn hx_v_reg.1.1
          (S.sites.torusInclusion_mem_surface hp hts) h1
      subst hxv_eq
      let F_tor : Euc2 → M := fun w => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (w, 0))
      have hcore_eq : discCoreMap4D E_x = F_tor ∘ p1bStep2_euc2BallDiffeo u₀ (2 * δ) := by
        funext w; change E_x.extMap (euc2ProdToEuc4 (w, 0)) = _; rw [hExt]; simp [F_tor, p1bStep2_euc2BallDiffeo_zero]
      have hEq_F : α u = F_tor u_v := hEq.trans (by rw [← discCoreMap4D_eq_core, hcore_eq]; rfl)
      have hEq_Fc : α u = (F_tor ∘ p1bStep2_euc2BallDiffeo u₀ (2 * δ)) v.1 := hEq_F
      rw [p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub α u hp hdom
        (by simpa [F_tor, complexToEuc2CLE_A8.apply_symm_apply] using hEq_F),
        complexToEuc2CLE_A8.apply_symm_apply]
      have hFtor_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ F_tor u_v :=
        ContMDiffAt.comp (g := p1bStep2_torusChartMap S Φ_emb p) (f := fun w : Euc2 => euc2ProdToEuc4 (w, 0)) u_v
          (hF_cd.contMDiffAt (hW_o.mem_nhds (hBox u_v hmem 0 (by simpa using hrn_pos))))
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt
      have hFtor_diff : DifferentiableAt ℝ (chartAt Euc4 (F_tor u_v) ∘ F_tor) u_v :=
        (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp u_v hFtor_cd)).differentiableAt (by simp)
      have hφ_bij := p1bStep2_euc2BallDiffeo_bijective_fderiv u₀ (by positivity : 0 < 2 * δ) v.1
      have hdet_ne : LinearMap.det (fderiv ℝ (p1bStep2_euc2BallDiffeo u₀ (2 * δ)) v.1).toLinearMap ≠ 0 :=
        p1bStep2_cover_det_ne_zero_of_bijective hφ_bij
      rw [hcore_eq, ← manifoldTransverseSign4D_swap orient hEq_Fc,
        manifoldTransverseSign4D_comp_diffeo_left orient hFtor_diff
          ((p1bStep2_euc2BallDiffeo_contDiff u₀ (2 * δ)).differentiable (by simp) v.1) hdet_ne,
        manifoldTransverseSign4D_swap orient hEq_F]
      split_ifs <;> simp only [one_mul, neg_one_mul, ne_eq, neg_eq_zero] <;> rfl

end GenPosPatch

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_regularInterior_local_framedDisc
