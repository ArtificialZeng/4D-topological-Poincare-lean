import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B2a0_LocalThinAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Part 04B2a: Sub-Disc-Confined Single Clean Pipe Step (`SwarmV5FinalM3_04B2a_ConfinedPipeStep4D`)

Provides `swarmV5FinalM3_confined_pipe_step`: pipes `D` into `g` along the pre-chosen smooth ellipse
`Φ_sub '' ClosedD2 ⊆ OpenD2` on `F`, fixing `{ρ_cap ≤ ‖p.1 - y_D‖}` **verbatim** and keeping every
modified framing point inside
`(D.framing '' {q : StandardHandle | ‖q.1 - y_D‖ < ρ_cap}) ∪ imgBall ∪ Set.range g.framing`
(never leaking out to `{1/2 ≤ ‖q.1‖}`!).

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ConfinedPipeStep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- Restrict `D` to the embedded affine sub-disc `u ↦ y_D + r_h • u` where `D.framing` is
injective on `{‖p.1 - y_D‖ ≤ r_h}`. -/
private lemma swarmV5FinalM3_build_affine_subdisc
    {K : Set M} {b_D : FramedDiskBoundary M K}
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (y_D : Euc 2) {r_h : ℝ} (hrh_pos : 0 < r_h)
    (hball_open : Metric.closedBall y_D r_h ⊆ OpenD2)
    (hinj : Set.InjOn D.framing {p : StandardHandle | ‖p.1.1 - y_D‖ ≤ r_h}) :
    ∃ (b_loc : FramedDiskBoundary M K) (D_loc : CInfFramedDisc b_loc),
      (∀ p : StandardHandle, D_loc.framing p = D.framing (⟨y_D + r_h • p.1.1,
        Metric.ball_subset_closedBall (hball_open (Metric.mem_closedBall.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh_pos.le]
          nlinarith [norm_le_one_of_closedD2 p.1, norm_nonneg p.1.1])))⟩, p.2)) ∧
      (∀ x w : Euc 2, D_loc.extMap (euc2ProdToEuc4 (x, w)) =
        D.extMap (euc2ProdToEuc4 (y_D + r_h • x, w))) ∧
      discCoreMap4D D_loc = discCoreMap4D D ∘ (fun u : Euc 2 => y_D + r_h • u) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_loc.extMap (handleToEuc4 p)) ∘ D_loc.extMap) (handleToEuc4 p))) := by
  have hmem : ∀ u : ClosedD2, y_D + r_h • u.1 ∈ ClosedD2 := fun u =>
    Metric.ball_subset_closedBall (hball_open (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh_pos.le]
      nlinarith [norm_le_one_of_closedD2 u, norm_nonneg u.1])))
  let lH : StandardHandle → StandardHandle := fun p => (⟨y_D + r_h • p.1.1, hmem p.1⟩, p.2)
  have hlH_cont : Continuous lH :=
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).const_smul r_h)).subtype_mk _).prodMk
      continuous_snd
  have hlH_in : ∀ p : StandardHandle, ‖(lH p).1.1 - y_D‖ ≤ r_h := fun p => by
    change ‖y_D + r_h • p.1.1 - y_D‖ ≤ r_h
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh_pos.le]
    nlinarith [norm_le_one_of_closedD2 p.1, norm_nonneg p.1.1]
  have hDloc_inj : Function.Injective (fun p => D.framing (lH p)) := fun p₁ p₂ h => by
    have he := hinj (hlH_in p₁) (hlH_in p₂) h
    exact Prod.ext
      (Subtype.ext (smul_right_injective (Euc 2) hrh_pos.ne'
        (add_left_cancel (congrArg Subtype.val (Prod.mk.inj he).1))))
      (Prod.mk.inj he).2
  have _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_loc : FramedDiskBoundary M K :=
    { map := fun q => D.framing (lH q.1)
      isEmbedding := ((D.framing.continuous.comp (hlH_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun _ _ h => Subtype.ext (hDloc_inj h)).isEmbedding
      disjoint_obstacle := D.disjoint_K.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨lH q.1, rfl⟩) }
  let L4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (y_D + r_h • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let L4i : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (r_h⁻¹ • ((euc4ToEuc2Prod z).1 - y_D), (euc4ToEuc2Prod z).2)
  have hL4_cd : ContDiff ℝ ∞ L4 := euc4ProdCLE.symm.contDiff.comp
    ((contDiff_const.add ((contDiff_const (c := r_h)).smul (contDiff_fst.comp euc4ProdCLE.contDiff))).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hL4i_cd : ContDiff ℝ ∞ L4i := euc4ProdCLE.symm.contDiff.comp
    (((contDiff_const (c := r_h⁻¹)).smul ((contDiff_fst.comp euc4ProdCLE.contDiff).sub contDiff_const)).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hL4_li : ∀ z, L4i (L4 z) = z := fun z => by
    dsimp only [L4, L4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrh_pos.ne', one_smul, Prod.mk.eta,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  let D_loc : CInfFramedDisc b_loc :=
    { framing := D.framing.comp ⟨lH, hlH_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨lH p, rfl⟩)
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => hDloc_inj h⟩
      extMap := D.extMap ∘ L4
      contMDiff_extMap := D.contMDiff_extMap.comp hL4_cd.contMDiff
      extMap_eq := fun p => by
        change D.extMap (L4 (handleToEuc4 p)) = D.framing (lH p)
        have : L4 (handleToEuc4 p) = handleToEuc4 (lH p) := by
          dsimp only [L4, lH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [this]; exact D.extMap_eq (lH p) }
  refine ⟨b_loc, D_loc, fun _ => rfl,
    fun x w => by change D.extMap (L4 (euc2ProdToEuc4 (x, w))) = _; dsimp only [L4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
    by funext u; change D.extMap (L4 (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (y_D + r_h • u, 0))
       dsimp only [L4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
    fun p => by
      have : L4 (handleToEuc4 p) = handleToEuc4 (lH p) := by
        dsimp only [L4, lH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact swarmW04D_bij_comp D.contMDiff_extMap.contMDiffAt (by rw [this]; exact hD_bij (lH p))
        (hL4_cd.differentiable (by simp) _) (swarmV5FinalM3_bij_fderiv_of_inv hL4_cd hL4i_cd hL4_li _)⟩

omit [SecondCountableTopology M] in
/-- Restrict `F` to the embedded ellipse sub-disc `Φ_sub '' ClosedD2 ⊆ OpenD2`. -/
private lemma swarmV5FinalM3_build_ellipse_subdisc
    {K : Set M} {b_F : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (Φ_sub : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ_sub) (hΦinv_cd : ContDiff ℝ ∞ Φ_sub.symm)
    (hΦ_open : Φ_sub '' ClosedD2 ⊆ OpenD2)
    (hF_no_dp : ∀ x₁ ∈ Φ_sub '' ClosedD2, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁) :
    ∃ (ε_emb : ℝ) (b_Fsub : FramedDiskBoundary M K) (F_sub : CInfFramedDisc b_Fsub),
      0 < ε_emb ∧ ε_emb ≤ 1 ∧
      (∀ u : ClosedD2, F_sub.core u = F.core ⟨Φ_sub u.1, Metric.ball_subset_closedBall (hΦ_open ⟨u.1, u.2, rfl⟩)⟩) ∧
      (∀ x w : Euc 2, F_sub.extMap (euc2ProdToEuc4 (x, w)) =
        F.extMap (euc2ProdToEuc4 (Φ_sub x, ε_emb • w))) ∧
      discCoreMap4D F_sub = discCoreMap4D F ∘ Φ_sub ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p))) := by
  let C_sub : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ Φ_sub '' ClosedD2}
  have hC_cpt : IsCompact C_sub :=
    (Topology.IsClosedEmbedding.subtypeVal (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isCompact_preimage
      ((isCompact_closedBall _ _).image hΦ_cd.continuous)
  obtain ⟨ε_emb, hεe_pos, hεe_le1, hεe_inj⟩ := swarmW10_disc_framing_injOn_compact_of_core_inj F hC_cpt
    (fun x₁ hx1 x₂ hx2 hEq => Subtype.ext (hF_no_dp x₁.1 hx1 x₂ (hEq.symm.trans (discCoreMap4D_eq_core F x₁).symm)).symm)
  let fH : StandardHandle → StandardHandle := fun p =>
    (⟨Φ_sub p.1.1, Metric.ball_subset_closedBall (hΦ_open ⟨p.1.1, p.1.2, rfl⟩)⟩,
     ⟨ε_emb • p.2.1, mem_closedBall_zero_iff.mpr (by
       rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]
       nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1])⟩)
  have hfH_cont : Continuous fH :=
    ((hΦ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul ε_emb).subtype_mk _)
  have hFinj : Function.Injective (fun p => F.framing (fH p)) := fun p₁ p₂ h => by
    have h1 := hεe_inj (fH p₁) (fH p₂) ⟨p₁.1.1, p₁.1.2, rfl⟩ ⟨p₂.1.1, p₂.1.2, rfl⟩
      (by change ‖ε_emb • p₁.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]
          nlinarith [norm_le_one_of_closedD2 p₁.2, norm_nonneg p₁.2.1])
      (by change ‖ε_emb • p₂.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]
          nlinarith [norm_le_one_of_closedD2 p₂.2, norm_nonneg p₂.2.1]) h
    exact Prod.ext
      (Subtype.ext (Φ_sub.injective (congrArg Subtype.val (Prod.mk.inj h1).1)))
      (Subtype.ext (smul_right_injective (Euc 2) hεe_pos.ne' (congrArg Subtype.val (Prod.mk.inj h1).2)))
  have _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_Fsub : FramedDiskBoundary M K :=
    { map := fun q => F.framing (fH q.1)
      isEmbedding := ((F.framing.continuous.comp (hfH_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun _ _ h => Subtype.ext (hFinj h)).isEmbedding
      disjoint_obstacle := F.disjoint_K.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨fH q.1, rfl⟩) }
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub (euc4ToEuc2Prod z).1, ε_emb • (euc4ToEuc2Prod z).2)
  let S4i : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub.symm (euc4ToEuc2Prod z).1, ε_emb⁻¹ • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 := euc4ProdCLE.symm.contDiff.comp
    ((hΦ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4i_cd : ContDiff ℝ ∞ S4i := euc4ProdCLE.symm.contDiff.comp
    ((hΦinv_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb⁻¹)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  let F_sub : CInfFramedDisc b_Fsub :=
    { framing := F.framing.comp ⟨fH, hfH_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨fH p, rfl⟩)
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h => hFinj h⟩
      extMap := F.extMap ∘ S4
      contMDiff_extMap := F.contMDiff_extMap.comp hS4_cd.contMDiff
      extMap_eq := fun p => by
        change F.extMap (S4 (handleToEuc4 p)) = F.framing (fH p)
        have : S4 (handleToEuc4 p) = handleToEuc4 (fH p) := by
          dsimp only [S4, fH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [this]; exact F.extMap_eq (fH p) }
  refine ⟨ε_emb, b_Fsub, F_sub, hεe_pos, hεe_le1,
    fun u => by
      change F.framing (⟨Φ_sub u.1, _⟩, ⟨ε_emb • 0, _⟩) = F.framing (⟨Φ_sub u.1, _⟩, ⟨0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _)),
    fun x w => by
      change F.extMap (S4 (euc2ProdToEuc4 (x, w))) = _; dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4],
    by funext u; change F.extMap (S4 (euc2ProdToEuc4 (u, 0))) = F.extMap (euc2ProdToEuc4 (Φ_sub u, 0))
       dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp,
    fun p => by
      have : S4 (handleToEuc4 p) = handleToEuc4 (fH p) := by
        dsimp only [S4, fH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact swarmW04D_bij_comp F.contMDiff_extMap.contMDiffAt (by rw [this]; exact hF_bij (fH p))
        (hS4_cd.differentiable (by simp) _) (swarmV5FinalM3_bij_fderiv_of_inv hS4_cd hS4i_cd (fun z => by
          dsimp only [S4, S4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
          rw [Φ_sub.symm_apply_apply, smul_smul, inv_mul_cancel₀ hεe_pos.ne', one_smul, Prod.mk.eta,
            euc2ProdToEuc4_euc4ToEuc2Prod]) _)⟩

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology M] in
/-- **Sub-Disc-Confined Single Clean Pipe Step (`swarmV5FinalM3_confined_pipe_step`)**. -/
theorem swarmV5FinalM3_confined_pipe_step
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (Φ_sub : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ_sub) (hΦinv_cd : ContDiff ℝ ∞ Φ_sub.symm)
    (hΦ_open : Φ_sub '' ClosedD2 ⊆ OpenD2)
    (hF_no_dp : ∀ x₁ ∈ Φ_sub '' ClosedD2, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    {xs' xe' : Euc 2} (hxs'_open : xs' ∈ OpenD2) (hxe'_open : xe' ∈ OpenD2) (hxse'_ne : xs' ≠ xe')
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F (Φ_sub xs'))
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D (Φ_sub xs') ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F (Φ_sub xe'))
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g)
      (Φ_sub xe') (sphereLocalCoord4D u_g) ≠ 0)
    (hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F '' (Φ_sub '' OpenD2) → x.1 = y_D)
    (hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (Φ_sub '' OpenD2) → w = u_g)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (Φ_sub '' OpenD2)) C_avoid)
    {r_tube_max ρ_cap ρ_loc_max : ℝ}
    (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) (hρ_loc_max : 0 < ρ_loc_max)
    (hball_open : Metric.closedBall y_D ρ_cap ⊆ OpenD2) :
    ∃ (D_new : CInfFramedDisc b_D) (ρ₀ c_cap : ℝ) (flip_b : Bool) (imgBall : Set M),
      0 < ρ₀ ∧ ρ₀ < ρ_cap ∧ 0 < c_cap ∧ 2 / (c_cap * ρ₀) < ρ_loc_max ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_new.extMap (handleToEuc4 p)) ∘ D_new.extMap) (handleToEuc4 p))) ∧
      imgBall ⊆ F.extMap '' (euc2ProdToEuc4 ''
        ((Φ_sub '' ClosedD2) ×ˢ Metric.ball (0 : Euc 2) (min 1 r_tube_max))) ∧
      imgBall ⊆ Set.range F.framing ∧
      Disjoint imgBall C_avoid ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖p.1.1 - y_D‖ → D_new.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ‖p.1.1 - y_D‖ < ρ_cap →
        D_new.framing p ∈ (D.framing '' {q : StandardHandle | ‖q.1.1 - y_D‖ < ρ_cap}) ∪
          imgBall ∪ Set.range g.framing) ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖x.1 - y_D‖ → D_new.core x = D.core x) ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 → ρ₀ < ‖x.1 - y_D‖ →
        discCoreMap4D D_new =ᶠ[𝓝 x.1] discCoreMap4D D) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖x.1 - y_D‖ → ‖x.1 - y_D‖ < ρ₀ →
        D_new.core x ∈ imgBall ∧ D_new.core x ∉ Set.range F.core) ∧
      Set.InjOn D_new.core {x : ClosedD2 | 1 / 2 * ρ₀ ≤ ‖x.1 - y_D‖ ∧ ‖x.1 - y_D‖ < ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2, 1 / 2 * ρ₀ ≤ ‖x₁.1 - y_D‖ → ‖x₁.1 - y_D‖ < ρ₀ →
        (ρ₀ ≤ ‖x₂.1 - y_D‖ ∨ ‖x₂.1 - y_D‖ < 1 / 2 * ρ₀) → D_new.core x₁ ≠ D_new.core x₂) ∧
      (∀ x : ClosedD2, ‖x.1 - y_D‖ ≤ 1 / 2 * ρ₀ →
        D_new.core x = g.core (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g (c_cap • (x.1 - y_D))))) ∧
      (∀ x : ClosedD2, ‖x.1 - y_D‖ < 1 / 2 * ρ₀ →
        discCoreMap4D D_new =ᶠ[𝓝 x.1] fun z : Euc 2 =>
          g.core (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g (c_cap • (z - y_D))))) := by
  classical
  -- Step 1: Locally thin `D` around `y_D` and extract embedded affine sub-disc `D_loc`.
  obtain ⟨U_li, hU_li, hU_inj⟩ :=
    D.locally_injective (⟨y_D, Metric.ball_subset_closedBall hy_D⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨δ_li, hδli_pos, hδli_sub⟩ := Metric.mem_nhds_iff.mp hU_li
  let r_loc : ℝ := min (ρ_cap / 2) (δ_li / 2)
  let ε_loc : ℝ := min 1 (δ_li / 2)
  have hrloc_pos : 0 < r_loc := lt_min (half_pos hρ_cap) (half_pos hδli_pos)
  have hrloc_lt : r_loc < ρ_cap := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_cap)
  have hεloc_pos : 0 < ε_loc := lt_min zero_lt_one (half_pos hδli_pos)
  obtain ⟨D_th, hDth_core, hDth_cmap, hDth_pt, hDth_out, hDth_fr_in, hDth_bij⟩ :=
    swarmV5FinalM3_local_fiber_thin D hD_bij y_D hrloc_pos hεloc_pos (min_le_left _ _)
      ((Metric.closedBall_subset_closedBall hrloc_lt.le).trans hball_open)
  let r_h : ℝ := r_loc / 2
  have hrh_pos : 0 < r_h := half_pos hrloc_pos
  have hrh_lt_rloc : r_h < r_loc := half_lt_self hrloc_pos
  have hball_rh : Metric.closedBall y_D r_h ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall (hrh_lt_rloc.trans hrloc_lt).le).trans hball_open
  have hDth_inj : Set.InjOn D_th.framing {p : StandardHandle | ‖p.1.1 - y_D‖ ≤ r_h} := by
    intro p₁ h1 p₂ h2 hEq; rw [hDth_fr_in p₁ h1, hDth_fr_in p₂ h2] at hEq
    have hm : ∀ p : StandardHandle, ‖p.1.1 - y_D‖ ≤ r_h →
        (p.1, (⟨ε_loc • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hεloc_pos.le]
          nlinarith [min_le_left (1 : ℝ) (δ_li / 2), norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1])⟩ : ClosedD2)) ∈ U_li :=
      fun p hp => hδli_sub (by
        rw [Metric.mem_ball, Prod.dist_eq]; refine max_lt ?_ ?_
        · change dist p.1.1 y_D < δ_li; rw [dist_eq_norm]; linarith [min_le_right (ρ_cap / 2) (δ_li / 2)]
        · change dist (ε_loc • p.2.1) (0 : Euc 2) < δ_li
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hεloc_pos.le]
          nlinarith [min_le_right (1 : ℝ) (δ_li / 2), norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1])
    have he := hU_inj (hm p₁ h1) (hm p₂ h2) hEq
    exact Prod.ext (Prod.mk.inj he).1
      (Subtype.ext (smul_right_injective (Euc 2) hεloc_pos.ne' (congrArg Subtype.val (Prod.mk.inj he).2)))
  obtain ⟨b_loc, D_loc, hDloc_fr, hDloc_ext, hDloc_cmap_th, hDloc_bij⟩ :=
    swarmV5FinalM3_build_affine_subdisc D_th hDth_bij y_D hrh_pos hball_rh hDth_inj
  have hDloc_cmap : discCoreMap4D D_loc = discCoreMap4D D ∘ (fun u : Euc 2 => y_D + r_h • u) := by
    rw [hDloc_cmap_th, hDth_cmap]
  -- Step 2: Build embedded ellipse sub-disc `F_sub` on `F`.
  obtain ⟨ε_emb, b_Fsub, F_sub, hεe_pos, hεe_le1, hFsub_core, hFsub_ext, hFsub_cmap, hFsub_bij⟩ :=
    swarmV5FinalM3_build_ellipse_subdisc F hF_bij Φ_sub hΦ_cd hΦinv_cd hΦ_open hF_no_dp
  -- Step 3: Run `swarmW12_exists_clean_pipeData_along_arc` on `(F_sub, D_loc, g)`.
  let F_out : Set M := F.core '' {x : ClosedD2 | x.1 ∉ Φ_sub '' OpenD2}
  let D_out : Set M := D.core '' {x : ClosedD2 | r_h ≤ ‖x.1 - y_D‖}
  have hFout_cpt : IsCompact F_out :=
    ((Φ_sub.isOpenMap OpenD2 Metric.isOpen_ball).isClosed_compl.preimage continuous_subtype_val).isCompact.image
      F.core.continuous
  have hDout_cpt : IsCompact D_out :=
    (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image D.core.continuous
  have hCext_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ (∅ : Set (Euc 2)))) (C_avoid ∪ F_out ∪ D_out) := by
    rw [sdiff_empty, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hC_disj.mono_left (by rintro _ ⟨u, hu, rfl⟩; rw [hFsub_cmap]; exact ⟨Φ_sub u, ⟨u, hu, rfl⟩, rfl⟩),
      Set.disjoint_left.mpr (by
        rintro _ ⟨u, hu, rfl⟩ ⟨x, hxo, hxE⟩; rw [hFsub_cmap] at hxE
        exact hxo ((hF_no_dp (Φ_sub u) ⟨u, Metric.ball_subset_closedBall hu, rfl⟩ x hxE) ▸ ⟨u, hu, rfl⟩))⟩,
      Set.disjoint_left.mpr (by
        rintro _ ⟨u, hu, rfl⟩ ⟨x, hxo, hxE⟩; rw [hFsub_cmap] at hxE
        have := hD_only x ⟨Φ_sub u, ⟨u, hu, rfl⟩, hxE.symm⟩
        have hx' : r_h ≤ ‖x.1 - y_D‖ := hxo; rw [this, sub_self, norm_zero] at hx'; linarith)⟩
  have hF_diff : ∀ x, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x =>
    ((contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D F).contMDiffAt (x := x))).2.contDiffAt
      (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D y_D) ∘ discCoreMap4D D) y_D :=
    ((contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D D).contMDiffAt (x := y_D))).2.contDiffAt
      (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hDF_eq' : discCoreMap4D D_loc 0 = discCoreMap4D F_sub xs' := by
    rw [hDloc_cmap, hFsub_cmap]; simp [hDF_eq]
  have hDF_tr' : manifoldTransverseSign4D orient (discCoreMap4D D_loc) (discCoreMap4D F_sub) 0 xs' ≠ 0 := by
    let aff : Euc 2 → Euc 2 := fun u => y_D + r_h • u
    let affi : Euc 2 → Euc 2 := fun u => r_h⁻¹ • (u - y_D)
    have haff_cd : ContDiff ℝ ∞ aff := contDiff_const.add (contDiff_id.const_smul r_h)
    have haffi_cd : ContDiff ℝ ∞ affi := (contDiff_id.sub contDiff_const).const_smul r_h⁻¹
    have haff_li : ∀ u, affi (aff u) = u := fun u => by
      dsimp only [aff, affi]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrh_pos.ne', one_smul]
    have haff0 : aff 0 = y_D := by simp [aff]
    rw [hDloc_cmap, manifoldTransverseSign4D_comp_diffeo_left orient (haff0.symm ▸ hD_diff)
      (haff_cd.differentiable (by simp) 0)
      (det_ne_zero_of_bijective_euc2 (swarmV5FinalM3_bij_fderiv_of_inv haff_cd haffi_cd haff_li 0))]
    refine mul_ne_zero (by split_ifs <;> decide) ?_
    rw [haff0]
    have hEq0 : discCoreMap4D D y_D = discCoreMap4D F_sub xs' := by rw [hFsub_cmap]; exact hDF_eq
    rw [← manifoldTransverseSign4D_swap orient hEq0, hFsub_cmap,
      manifoldTransverseSign4D_comp_diffeo_left orient (hF_diff (Φ_sub xs'))
        (hΦ_cd.differentiable (by simp) xs')
        (det_ne_zero_of_bijective_euc2 (swarmV5FinalM3_bij_fderiv_of_inv hΦ_cd hΦinv_cd Φ_sub.left_inv xs')),
      manifoldTransverseSign4D_swap orient hDF_eq]
    exact mul_ne_zero (by split_ifs <;> decide) hDF_transv
  have hgF_tr' : manifoldTransverseSign4D orient (discCoreMap4D F_sub) (sphereLocalCoreMap4D g u_g)
      xe' (sphereLocalCoord4D u_g) ≠ 0 := by
    rw [hFsub_cmap, manifoldTransverseSign4D_comp_diffeo_left orient (hF_diff (Φ_sub xe'))
      (hΦ_cd.differentiable (by simp) xe')
      (det_ne_zero_of_bijective_euc2 (swarmV5FinalM3_bij_fderiv_of_inv hΦ_cd hΦinv_cd Φ_sub.left_inv xe'))]
    exact mul_ne_zero (by split_ifs <;> decide) hgF_transv
  have hFsub_ndp : ∀ x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)), ∀ x₂ : ClosedD2,
      F_sub.core x₂ = discCoreMap4D F_sub x₁ → x₂.1 = x₁ := fun x₁ hx1 x₂ hEq => by
    rw [hFsub_cmap, hFsub_core] at hEq
    exact Φ_sub.injective (hF_no_dp (Φ_sub x₁) ⟨x₁, Metric.ball_subset_closedBall hx1.1, rfl⟩ _ hEq)
  obtain ⟨D_m_loc, g_m, T_loc, r_supp_loc, r_out', K_arc', flip_b,
    hTlx, hTlρ_s, hrs_lt, hTlu, hTllat, hTlη,
    hDml_core, hDml_rng, _, hDml_ext, _, hDml_bij,
    _, _, hgm_rng, hgm_bij,
    _, hK'_sub, _, _, hro'_pos, hro'_le, hImg_sub', hCext_disj', hPA_imp,
    hgm_flip, htube_inj_l, hD_tube_disj_l, hg_tube_disj_l⟩ :=
    swarmW12_exists_clean_pipeData_along_arc orient F_sub hFsub_bij D_loc hDloc_bij g hg_bij
      hxs'_open hxe'_open hxse'_ne Set.finite_empty (notMem_empty _) (notMem_empty _)
      (mem_ball_zero_iff.mpr (by norm_num)) hDF_eq' hDF_tr' u_g
      (by rw [hFsub_cmap]; exact hgF_eq) hgF_tr'
      (fun x₁ x₂ h1 h2 hEq => (hFsub_ndp x₁ h1 ⟨x₂, Metric.ball_subset_closedBall h2.1⟩
        ((discCoreMap4D_eq_core F_sub _).symm.trans hEq.symm)).symm)
      (fun u ⟨v, hv, hEq⟩ => by
        rw [hFsub_cmap] at hEq
        have hloc_c : D_loc.core u = D.core ⟨y_D + r_h • u.1,
            Metric.ball_subset_closedBall (hball_rh (Metric.mem_closedBall.mpr (by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh_pos.le]
              nlinarith [norm_le_one_of_closedD2 u, norm_nonneg u.1])))⟩ := by
          rw [← hDth_core]; exact hDloc_fr (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpt := hD_only _ ⟨Φ_sub v, ⟨v, hv.1, rfl⟩, hEq.trans hloc_c⟩
        simpa [hrh_pos.ne'] using hpt)
      (fun w ⟨v, hv, hEq⟩ => by rw [hFsub_cmap] at hEq; exact hg_only w ⟨Φ_sub v, ⟨v, hv.1, rfl⟩, hEq⟩)
      ((hC_cpt.union hFout_cpt).union hDout_cpt) hCext_disj
      (div_pos hr_tube_max hεe_pos) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hρ_loc_max)
  have hrs_lt_half : r_supp_loc < 1 / 2 := hrs_lt.trans_le (min_le_left _ _)
  -- Step 4: Glue `D_m_loc` back into `D_th`.
  obtain ⟨D_m, hDm_core_th, hDm_ext_in, hDm_out_th, hDm_in_loc, hDm_bij⟩ :=
    swarmV5FinalM3_glue_local_disc D_th hDth_bij D_m_loc hDml_bij y_D hrh_pos hrs_lt_half hball_rh
      (fun u => by
        rw [congrFun (congrArg DFunLike.coe hDml_core) u]
        exact hDloc_fr (u, ⟨0, mem_closedBall_self zero_le_one⟩))
      (fun x w hx => by rw [hDml_ext x w (by simpa using hx), hDloc_ext])
  have hDm_core : D_m.core = D.core := hDm_core_th.trans hDth_core
  -- Step 5: Rescale `T_loc` to `T_sc` and run 1-element `swarmW04CMultiTube`.
  let ρ₀ : ℝ := r_h * T_loc.ρ₀
  have hρ₀_pos : 0 < ρ₀ := mul_pos hrh_pos T_loc.ρ₀_pos
  have hρ₀_lt_rh : ρ₀ < r_h := by nlinarith [T_loc.ρ₀_pos]
  have hρ₀_lt_cap : ρ₀ < ρ_cap := hρ₀_lt_rh.trans (hrh_lt_rloc.trans hrloc_lt)
  have hsc_id : ∀ x : Euc 2, ρ₀⁻¹ • (x - y_D) = T_loc.ρ₀⁻¹ • (r_h⁻¹ • (x - y_D) - T_loc.x₀) := fun x => by
    rw [hTlx, sub_zero, smul_smul]; dsimp only [ρ₀]; rw [mul_inv_rev]
  have hnorm_sc : ∀ x : Euc 2, ‖r_h⁻¹ • (x - y_D) - T_loc.x₀‖ = ‖x - y_D‖ / r_h := fun x => by
    rw [hTlx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrh_pos.le), inv_mul_eq_div]
  obtain ⟨T_sc, hTx, hTρ, hTlat, hTu, hTη, hTpc⟩ :
      ∃ T : SmoothPipeTubingData D_m g_m,
        T.x₀ = y_D ∧ T.ρ₀ = ρ₀ ∧ T.latR = T_loc.latR ∧ T.u₀ = u_g ∧
        T.η = T_loc.η ∧ T.pipeChart = T_loc.pipeChart :=
    ⟨{ x₀ := y_D, ρ₀ := ρ₀, ρ₀_pos := hρ₀_pos
       ball_in_open := (Metric.closedBall_subset_closedBall hρ₀_lt_cap.le).trans hball_open
       u₀ := u_g, latR := T_loc.latR, latR_pos := T_loc.latR_pos
       η := T_loc.η, η_pos := T_loc.η_pos, η_small := T_loc.η_small
       pipeChart := T_loc.pipeChart, pipe_scale := T_loc.pipe_scale
       match_disc := fun x w h1 h2 => by
         rw [hDm_ext_in x w (h2.trans_lt hρ₀_lt_rh),
           T_loc.match_disc (r_h⁻¹ • (x - y_D)) w
             (by rw [hnorm_sc, lt_div_iff₀ hrh_pos]; dsimp only [ρ₀] at h1; linarith)
             (by rw [hnorm_sc, div_le_iff₀ hrh_pos]; dsimp only [ρ₀] at h2; linarith),
           ← hsc_id x]
       match_dual := fun x w h1 h2 => by
         have hm := T_loc.match_dual (r_h⁻¹ • (x - y_D)) w
           (by rw [hnorm_sc, le_div_iff₀ hrh_pos]; dsimp only [ρ₀] at h1; linarith)
           (by rw [hnorm_sc, div_lt_iff₀ hrh_pos]; dsimp only [ρ₀] at h2; linarith)
         rw [← hsc_id x, hTlu] at hm; exact hm
       dual_loc_inj := hTlu ▸ T_loc.dual_loc_inj }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let TU : ∀ _ : Unit, SmoothPipeTubingData D_m g_m := fun _ => T_sc
  have hdisjU : SwarmW04CBallsDisjoint TU := fun () () h => (h rfl).elim
  have hηU : ∀ _ : Unit, T_sc.η ≤ swarmW04CEtaTube := fun () => hTη.symm ▸ hTlη
  let D_new : CInfFramedDisc b_D := swarmW04CMultiTube TU hdisjU hηU
  let c_cap : ℝ := (2 * T_loc.latR * ρ₀)⁻¹
  have hc_pos : 0 < c_cap := inv_pos.mpr (mul_pos (mul_pos two_pos T_loc.latR_pos) hρ₀_pos)
  have hc_sm : 2 / (c_cap * ρ₀) < ρ_loc_max := by
    have heq : 2 / (c_cap * ρ₀) = T_loc.ρ₀ := by
      dsimp only [c_cap]; rw [hTllat]; field_simp [T_loc.ρ₀_pos.ne', hρ₀_pos.ne']; ring
    rw [heq]; exact hTlρ_s.trans (hrs_lt.trans_le (min_le_right _ _))
  have hTube_sub : F_sub.extMap '' (euc2ProdToEuc4 '' (K_arc' ×ˢ Metric.ball (0 : Euc 2) r_out')) ⊆
      F.extMap '' (euc2ProdToEuc4 '' ((Φ_sub '' ClosedD2) ×ˢ Metric.ball (0 : Euc 2) (min 1 r_tube_max))) := by
    rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
    refine ⟨euc2ProdToEuc4 (Φ_sub u, ε_emb • w), ⟨(Φ_sub u, ε_emb • w),
      ⟨⟨u, Metric.ball_subset_closedBall (hK'_sub hu).1, rfl⟩, ?_⟩, rfl⟩, (hFsub_ext u w).symm⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
    have hle : ε_emb * r_out' ≤ min 1 r_tube_max := le_min
      ((mul_le_mul hεe_le1 (hro'_le.trans (min_le_left _ _)) hro'_pos.le zero_le_one).trans_eq (one_mul 1))
      ((mul_le_mul_of_nonneg_left (hro'_le.trans (min_le_right _ _)) hεe_pos.le).trans
        (by rw [mul_div_cancel₀ _ hεe_pos.ne']))
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hεe_pos).trans_le hle
  have hImg_F : T_loc.pipeChart.imgBall ⊆ Set.range F.framing := fun _ hy => by
    obtain ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩ := hTube_sub (hImg_sub' hy)
    exact ⟨(⟨x, Metric.ball_subset_closedBall (hΦ_open hx)⟩,
            ⟨w, Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hw)⟩),
      (F.extMap_eq _).symm⟩
  have hImg_Cext := hCext_disj'.mono_left hImg_sub'
  have hco : ∀ x : ClosedD2, ρ₀ ≤ ‖x.1 - y_D‖ → D_new.core x = D.core x := fun x hx => by
    change D_new.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = D.core x
    rw [swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU)
      (fun () => by dsimp only [TU]; rwa [hTx, hTρ])]
    exact congrFun (congrArg DFunLike.coe hDm_core) x
  have hteq : ∀ p : StandardHandle, 1 / 2 * ρ₀ ≤ ‖p.1.1 - y_D‖ → ‖p.1.1 - y_D‖ ≤ ρ₀ →
      D_new.framing p = T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
        (euc2ProdToEuc4 (ρ₀⁻¹ • (p.1.1 - y_D), p.2.1))) := fun p h1 h2 => by
    have := swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (by dsimp only [TU]; rwa [hTx, hTρ]) (by dsimp only [TU]; rwa [hTx, hTρ])
    simpa only [TU, hTx, hTρ, hTη, hTpc] using this
  have htmem : ∀ p : StandardHandle, 1 / 2 * ρ₀ ≤ ‖p.1.1 - y_D‖ → ‖p.1.1 - y_D‖ ≤ ρ₀ →
      D_new.framing p ∈ T_loc.pipeChart.imgBall := fun p h1 h2 => by
    rw [hteq p h1 h2]
    have hm := swarmW04C_tube_handle_mem T_sc (by rwa [hTx, hTρ]) (by rwa [hTx, hTρ])
    rw [hTx, hTρ, hTη] at hm
    exact T_loc.pipeChart.scaledEmbed_subset_imgBall T_loc.pipe_scale.le ⟨_, hm.1, rfl⟩
  have hci : ∀ x : ClosedD2, ‖x.1 - y_D‖ ≤ 1 / 2 * ρ₀ →
      D_new.core x = g.core (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g (c_cap • (x.1 - y_D)))) := fun x hx => by
    change D_new.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (by dsimp only [TU]; rwa [hTx, hTρ])]
    have hfl0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext i; fin_cases i <;> simp [swarmW04CFlip]
    change g_m.extMap (swarmW04CSpherePt T_sc x.1, swarmW04CFlip 0) = _
    rw [hfl0, g_m.extMap_eq ⟨swarmW04CSpherePt T_sc x.1,
        sphereReflectTo_mem_sphere T_sc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
        ⟨0, mem_closedBall_self zero_le_one⟩]
    change g_m.core _ = _; rw [hgm_flip]
    congr 2; apply Subtype.ext
    change sphereReflectTo T_sc.u₀ (sphereS2HemisphereMinus ((2 * T_sc.latR)⁻¹ • (T_sc.ρ₀⁻¹ • (x.1 - T_sc.x₀)))) = _
    rw [hTu, hTlat, hTρ, hTx, smul_smul]; congr 3; dsimp only [c_cap]; rw [mul_inv_rev, mul_comm]
    ring
  let hmkU : ∀ (x : Euc 2), ‖x - y_D‖ ≤ r_h → ClosedD2 := fun x hx =>
    ⟨r_h⁻¹ • (x - y_D), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrh_pos.le), inv_mul_eq_div, div_le_one hrh_pos]; exact hx)⟩
  refine ⟨D_new, ρ₀, c_cap, flip_b, T_loc.pipeChart.imgBall, hρ₀_pos, hρ₀_lt_cap, hc_pos, hc_sm,
    swarmW07_multiExt_bijective_fderiv hDm_bij (fun () => hgm_bij) TU hdisjU hηU,
    hImg_sub'.trans hTube_sub, hImg_F,
    hImg_Cext.mono_right (Set.subset_union_left.trans Set.subset_union_left),
    fun p hp => by
      rw [swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU)
        (fun () => by dsimp only [TU]; rw [hTx, hTρ]; exact hρ₀_lt_cap.le.trans hp),
        hDm_out_th p (by nlinarith), hDth_out p (hrloc_lt.le.trans hp)],
    fun p hp => by
      by_cases h1 : ρ₀ ≤ ‖p.1.1 - y_D‖
      · rw [swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU)
          (fun () => by dsimp only [TU]; rwa [hTx, hTρ])]; left; left
        by_cases hrh : ‖p.1.1 - y_D‖ < r_h
        · obtain ⟨ql, hql⟩ := hDml_rng (hDm_in_loc p hrh)
          rw [← hql, hDloc_fr]; obtain ⟨w', hw'⟩ := hDth_pt _
          refine ⟨(_, w'), ?_, hw'.symm⟩
          change ‖y_D + r_h • ql.1.1 - y_D‖ < ρ_cap
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrh_pos.le]
          nlinarith [norm_le_one_of_closedD2 ql.1, norm_nonneg ql.1.1]
        · push Not at hrh; rw [hDm_out_th p (by nlinarith)]
          obtain ⟨w', hw'⟩ := hDth_pt p; exact ⟨(p.1, w'), hp, hw'.symm⟩
      · push Not at h1
        by_cases h2 : 1 / 2 * ρ₀ ≤ ‖p.1.1 - y_D‖
        · exact Or.inl (Or.inr (htmem p h2 h1.le))
        · push Not at h2; right
          rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) ()
            (by dsimp only [TU]; rw [hTx, hTρ]; exact h2.le)]
          have hfln : ‖swarmW04CFlip p.2.1‖ = ‖p.2.1‖ := by
            have hsq : ‖swarmW04CFlip p.2.1‖ ^ 2 = ‖p.2.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
              simp [swarmW04CFlip, Real.norm_eq_abs]
            nlinarith [norm_nonneg (swarmW04CFlip p.2.1), norm_nonneg p.2.1]
          rw [g_m.extMap_eq ⟨swarmW04CSpherePt T_sc p.1.1,
            sphereReflectTo_mem_sphere T_sc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
            ⟨swarmW04CFlip p.2.1, mem_closedBall_zero_iff.mpr (hfln ▸ norm_le_one_of_closedD2 p.2)⟩]
          exact hgm_rng ⟨_, rfl⟩,
    hco,
    fun x hx1 hx => by
      have ho : IsOpen (OpenD2 ∩ {z : Euc 2 | ρ₀ < ‖z - y_D‖}) :=
        isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      refine Filter.eventually_of_mem (ho.mem_nhds ⟨mem_ball_zero_iff.mpr hx1, hx⟩) fun z hz => ?_
      rw [discCoreMap4D_eq_core D_new ⟨z, Metric.ball_subset_closedBall hz.1⟩,
          discCoreMap4D_eq_core D ⟨z, Metric.ball_subset_closedBall hz.1⟩]
      exact hco _ hz.2.le,
    fun x h1 h2 => by
      refine ⟨htmem (x, ⟨0, mem_closedBall_self zero_le_one⟩) h1 h2.le, ?_⟩
      rintro ⟨y, hy⟩
      have hyt : D_new.core x ∈ T_loc.pipeChart.imgBall :=
        htmem (x, ⟨0, mem_closedBall_self zero_le_one⟩) h1 h2.le
      rw [← hy] at hyt
      have hy_in : y.1 ∈ Φ_sub '' OpenD2 := by
        by_contra hno
        exact Set.disjoint_left.mp (hImg_Cext.mono_right (Set.subset_union_right.trans Set.subset_union_left))
          hyt ⟨y, hno, rfl⟩
      obtain ⟨u, hu, huEq⟩ := hy_in
      have hy_fs : F.core y = F_sub.core ⟨u, Metric.ball_subset_closedBall hu⟩ := by
        rw [hFsub_core]; congr 1; exact Subtype.ext huEq.symm
      have hu_lo : (1 / 2 : ℝ) ≤ ‖ρ₀⁻¹ • (x.1 - y_D)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le), inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith
      have hu_hi : ‖ρ₀⁻¹ • (x.1 - y_D)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le), inv_mul_eq_div, div_le_one hρ₀_pos]; exact h2.le
      have hbd := (swarmW04C_tube_bounds T_loc.η_pos T_loc.η_small hu_lo hu_hi (w := (0 : Euc 2)) (by norm_num)).1
      have hte : D_new.core x = T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
          (euc2ProdToEuc4 (ρ₀⁻¹ • (x.1 - y_D), 0))) := hteq (x, ⟨0, mem_closedBall_self zero_le_one⟩) h1 h2.le
      obtain ⟨z, ⟨hzA, hz2⟩, hzEq⟩ := hPA_imp hFsub_ndp ⟨⟨_, hy_fs.symm.trans (hy.trans hte)⟩, ⟨_, hbd, rfl⟩⟩
      exact swarmW04C_tube_not_mem_planeA T_loc.η_pos T_loc.η_small hu_lo hu_hi (w := (0 : Euc 2)) (by norm_num)
        ((T_loc.pipeChart.scaledEmbed_injOn T_loc.pipe_scale.le hz2 hbd hzEq) ▸ hzA),
    fun x₁ hx1 x₂ hx2 hEq => by
      let u₁ : ClosedD2 := hmkU x₁.1 (hx1.2.trans hρ₀_lt_rh).le
      let u₂ : ClosedD2 := hmkU x₂.1 (hx2.2.trans hρ₀_lt_rh).le
      have he1 : D_new.core x₁ = T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
          (euc2ProdToEuc4 (ρ₀⁻¹ • (x₁.1 - y_D), 0))) := hteq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) hx1.1 hx1.2.le
      have he2 : D_new.core x₂ = T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
          (euc2ProdToEuc4 (ρ₀⁻¹ • (x₂.1 - y_D), 0))) := hteq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) hx2.1 hx2.2.le
      have hEq' : T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
          (euc2ProdToEuc4 (T_loc.ρ₀⁻¹ • (u₁.1 - 0), 0))) =
          T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
          (euc2ProdToEuc4 (T_loc.ρ₀⁻¹ • (u₂.1 - 0), 0))) := by
        have hs1 : ρ₀⁻¹ • (x₁.1 - y_D) = T_loc.ρ₀⁻¹ • (u₁.1 - 0) := by rw [← hTlx]; exact hsc_id x₁.1
        have hs2 : ρ₀⁻¹ • (x₂.1 - y_D) = T_loc.ρ₀⁻¹ • (u₂.1 - 0) := by rw [← hTlx]; exact hsc_id x₂.1
        rw [← hs1, ← hs2, ← he1, ← he2]; exact hEq
      have hn1 : ‖u₁.1 - 0‖ = ‖x₁.1 - y_D‖ / r_h := by rw [← hTlx]; exact hnorm_sc x₁.1
      have hn2 : ‖u₂.1 - 0‖ = ‖x₂.1 - y_D‖ / r_h := by rw [← hTlx]; exact hnorm_sc x₂.1
      have hu := htube_inj_l
        ⟨by rw [hn1, le_div_iff₀ hrh_pos]; linarith [show 1 / 2 * (r_h * T_loc.ρ₀) ≤ ‖x₁.1 - y_D‖ from hx1.1],
         by rw [hn1, div_lt_iff₀ hrh_pos]; linarith [show ‖x₁.1 - y_D‖ < r_h * T_loc.ρ₀ from hx1.2]⟩
        ⟨by rw [hn2, le_div_iff₀ hrh_pos]; linarith [show 1 / 2 * (r_h * T_loc.ρ₀) ≤ ‖x₂.1 - y_D‖ from hx2.1],
         by rw [hn2, div_lt_iff₀ hrh_pos]; linarith [show ‖x₂.1 - y_D‖ < r_h * T_loc.ρ₀ from hx2.2]⟩ hEq'
      exact Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hrh_pos.ne')
        (congrArg Subtype.val hu))),
    fun x₁ x₂ h1 h2 hx2 hEq => by
      let u₁ : ClosedD2 := hmkU x₁.1 (h2.trans hρ₀_lt_rh).le
      have he1 : D_new.core x₁ = T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
          (euc2ProdToEuc4 (ρ₀⁻¹ • (x₁.1 - y_D), 0))) := hteq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) h1 h2.le
      have hs1 : ρ₀⁻¹ • (x₁.1 - y_D) = T_loc.ρ₀⁻¹ • (u₁.1 - 0) := by rw [← hTlx]; exact hsc_id x₁.1
      have hn1 : ‖u₁.1 - 0‖ = ‖x₁.1 - y_D‖ / r_h := by rw [← hTlx]; exact hnorm_sc x₁.1
      have hlo1 : 1 / 2 * T_loc.ρ₀ ≤ ‖u₁.1 - 0‖ := by rw [hn1, le_div_iff₀ hrh_pos]; dsimp only [ρ₀] at h1; linarith
      have hhi1 : ‖u₁.1 - 0‖ < T_loc.ρ₀ := by rw [hn1, div_lt_iff₀ hrh_pos]; dsimp only [ρ₀] at h2; linarith
      rcases hx2 with hge | hlt
      · rw [hco x₂ hge] at hEq
        by_cases hr : r_h ≤ ‖x₂.1 - y_D‖
        · exact Set.disjoint_left.mp (hImg_Cext.mono_right Set.subset_union_right)
            (htmem (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) h1 h2.le) ⟨x₂, hr, hEq.symm⟩
        · push Not at hr
          let u₂ : ClosedD2 := hmkU x₂.1 hr.le
          have hd2 : D.core x₂ = D_loc.core u₂ := by
            rw [← hDth_core]
            change D_th.framing (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) =
              D_loc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
            rw [hDloc_fr]
            congr 1; refine Prod.ext (Subtype.ext ?_) rfl
            change x₂.1 = y_D + r_h • (r_h⁻¹ • (x₂.1 - y_D))
            rw [smul_smul, mul_inv_cancel₀ hrh_pos.ne', one_smul, add_sub_cancel]
          have hEq' : T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
              (euc2ProdToEuc4 (T_loc.ρ₀⁻¹ • (u₁.1 - 0), 0))) = D_loc.core u₂ := by
            rw [← hs1, ← he1, ← hd2]; exact hEq
          exact hD_tube_disj_l u₁ u₂ hlo1 hhi1
            (by rw [show ‖u₂.1 - 0‖ = ‖x₂.1 - y_D‖ / r_h by rw [← hTlx]; exact hnorm_sc x₂.1,
              le_div_iff₀ hrh_pos]; dsimp only [ρ₀] at hge; linarith) hEq'
      · let u₂ : ClosedD2 := hmkU x₂.1 (by linarith)
        have hgm2 : D_new.core x₂ = g_m.core ⟨swarmW04CSpherePt T_loc u₂.1,
            sphereReflectTo_mem_sphere T_loc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ := by
          rw [hci x₂ hlt.le, hgm_flip]; congr 2; apply Subtype.ext
          change sphereReflectTo u_g (sphereS2HemisphereMinus (c_cap • (x₂.1 - y_D))) =
            sphereReflectTo T_loc.u₀ (sphereS2HemisphereMinus
              ((2 * T_loc.latR)⁻¹ • (T_loc.ρ₀⁻¹ • (r_h⁻¹ • (x₂.1 - y_D) - T_loc.x₀))))
          rw [← hsc_id x₂.1, hTlu, smul_smul]; congr 3; dsimp only [c_cap]; rw [mul_inv_rev, mul_comm]
        have hEq' : T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
            (euc2ProdToEuc4 (T_loc.ρ₀⁻¹ • (u₁.1 - 0), 0))) =
            g_m.core ⟨swarmW04CSpherePt T_loc u₂.1,
              sphereReflectTo_mem_sphere T_loc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ := by
          rw [← hs1, ← he1, ← hgm2]; exact hEq
        exact hg_tube_disj_l u₁ u₂ hlo1 hhi1
          (by rw [show ‖u₂.1 - 0‖ = ‖x₂.1 - y_D‖ / r_h by rw [← hTlx]; exact hnorm_sc x₂.1,
            div_lt_iff₀ hrh_pos]; dsimp only [ρ₀] at hlt; linarith) hEq',
    hci,
    fun x hx => by
      have hbi : Metric.ball y_D (1 / 2 * ρ₀) ⊆ OpenD2 := fun _ hz =>
        hball_open (Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hz]))
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm])) fun z hz => ?_
      rw [discCoreMap4D_eq_core D_new ⟨z, Metric.ball_subset_closedBall (hbi hz)⟩]
      exact hci _ (by have := Metric.mem_ball.mp hz; rw [dist_eq_norm] at this; exact this.le)⟩

end ConfinedPipeStep

end Poincare4DModern.Core
