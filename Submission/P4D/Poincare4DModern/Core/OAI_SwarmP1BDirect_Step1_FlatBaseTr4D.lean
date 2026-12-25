import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_TorusPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 4c): Simultaneous Torus-Clearing & Flat-Base Transversality
(`OAI_SwarmP1BDirect_Step1_FlatBaseTr4D`)

Exports `step1_push_family_to_transverse_base`: pushes a finite cap family off all punctured-torus
cores of `S_B` and makes it transverse to `S_B.baseMap  (strictRootPuncturedBase × {0})` via a
single global ambient diffeomorphism supported in `V \ Z_fix`, avoiding double points `P_dp` and
forbidden base points `P_avoid`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 3 — Full Torus Push-Off + Flat-Base Bumped-Translation Transversality -/

section FlatBaseTransversality

private def step1_torusAngleBox : Set Euc2 :=
  {u | u 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ u 1 ∈ Set.Icc (-Real.pi) Real.pi}

private lemma step1_isCompact_torusAngleBox : IsCompact step1_torusAngleBox := by
  let f : ℝ × ℝ → Euc2 := fun p => WithLp.toLp 2 ![p.1, p.2]
  have hfc : Continuous f := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
  have hEq : step1_torusAngleBox = f '' (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    ext x; constructor
    · intro hx; exact ⟨(x 0, x 1), hx, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨⟨a, c⟩, h, rfl⟩; exact h
  rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image hfc

private def step1_seamZero (g : ℕ) (l : Fin g) (u : Euc2) : Euc4 :=
  euc2ProdToEuc4 (punctureCenter g l + punctureRadius g • rotAngle2D (u 0) torusBaseE0, 0)

private lemma step1_contDiff_seamZero (g : ℕ) (l : Fin g) : ContDiff ℝ ∞ (step1_seamZero g l) := by
  have hr := step1_contDiff_rotAngleBaseE0
  exact contDiff_euc2ProdToEuc4.comp
    ((contDiff_const.add ((hr.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).const_smul (punctureRadius g))).prodMk
      contDiff_const)

/-- **Master Torus-Clearing + Flat-Base Transversality Diffeomorphism (`step1_push_family_to_transverse_base`)**:
Given `S_B : SmoothModelSurfaceStage4D b_B`, a finite family of caps `C : ∀ i : Fin N, SmoothCap4D (b_C i)`,
open `V ⊇ S_B.coreSurface`, closed `Z_fix` disjoint from `(⋃ i, range (C i).disc.core) ∩ S_B.coreSurface`
and from `⋃ l, S_B.torusMap l '' modelPuncturedTorusCore` (containing `K`, `range b_B.map`,
`∀ i, range (b_C i).map`, etc.), a finite set `P_dp ⊆ M` of double points of `C` to keep off `S_B.coreSurface`,
and a finite set `P_avoid ⊆ strictRootPuncturedBase g_B` of forbidden base points:
constructs a **SINGLE global `SmoothDiffeo4D M` `Φ`** supported in `V \ Z_fix` such that:
1. `Φ '' range (C i).disc.core` is **100% DISJOINT** from `⋃ l, S_B.torusMap l '' modelPuncturedTorusCore`
   (including all `punctureSeam l`!),
2. Every intersection of `Φ ∘ discCoreMap4D (C i).disc` with `S_B.toThickened.coreSurface` lies
   strictly inside `S_B.baseMap '' (euc2ProdToEuc4 '' (strictRootPuncturedBase g_B ×ˢ {0}))`,
3. `Φ ∘ discCoreMap4D (C i).disc` is **MANIFOLD-TRANSVERSE** (`IsManifoldTransverseAt 4`) to
   `fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))` at EVERY `(x, u) ∈ ClosedD2 × strictRootPuncturedBase g_B`,
4. `{p : ClosedD2 × Euc2 | p.2 ∈ strictRootPuncturedBase g_B ∧ Φ ((C i).disc.core p.1) = S_B.baseMap (euc2ProdToEuc4 (p.2, 0))}`
   is **FINITE** (and disjoint from `P_avoid`!),
5. `Φ '' P_dp` is **100% DISJOINT** from `S_B.toThickened.coreSurface`! -/
private lemma step1_transverse_const_left_ne
    {β : Euc2 → Euc4} {q : Euc4} {x y : Euc2}
    (htr : IsTransverseAt (fun _ : Euc2 => q) β x y) : q ≠ β y := by
  intro hEq
  have htop := htr hEq
  have h0 : fderiv ℝ (fun _ : Euc2 => q) x = 0 := fderiv_const_apply q
  rw [h0] at htop
  have hrange : LinearMap.range (fderiv ℝ β y).toLinearMap = ⊤ := by simpa using htop
  have hle : Module.finrank ℝ Euc4 ≤ Module.finrank ℝ Euc2 := by
    rw [← finrank_top ℝ Euc4, ← hrange]
    exact LinearMap.finrank_range_le (fderiv ℝ β y).toLinearMap
  simp [Euc4, Euc2] at hle

private lemma step1_transverse_const_right_ne
    {α : Euc2 → Euc4} {q : Euc4} {x y : Euc2}
    (htr : IsTransverseAt α (fun _ : Euc2 => q) x y) : α x ≠ q := by
  intro hEq
  have htop := htr hEq
  have h0 : fderiv ℝ (fun _ : Euc2 => q) y = 0 := fderiv_const_apply q
  rw [h0] at htop
  have hrange : LinearMap.range (fderiv ℝ α x).toLinearMap = ⊤ := by simpa using htop
  have hle : Module.finrank ℝ Euc4 ≤ Module.finrank ℝ Euc2 := by
    rw [← finrank_top ℝ Euc4, ← hrange]
    exact LinearMap.finrank_range_le (fderiv ℝ α x).toLinearMap
  simp [Euc4, Euc2] at hle

private def step1_torusAngleDom : Set Euc2 :=
  step1_torusAngleBox ∩ {t | (1 / 16 : ℝ) ≤
    ‖rotAngle2D (t 0) torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D (t 1) torusBaseE0 - torusBaseE0‖ ^ 2}

private lemma step1_isCompact_torusAngleDom : IsCompact step1_torusAngleDom := by
  have hr := step1_contDiff_rotAngleBaseE0.continuous
  refine step1_isCompact_torusAngleBox.inter_right (isClosed_le continuous_const ?_)
  exact ((hr.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
    (continuous_const : Continuous (fun _ : Euc2 => torusBaseE0))).norm.pow 2 |>.add
    (((hr.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub
      (continuous_const : Continuous (fun _ : Euc2 => torusBaseE0))).norm.pow 2)

private lemma step1_bump_shift_is_diffeo
    {χ : Euc4 → ℝ} {K_g : Set Euc4}
    (hχ_cd : ContDiff ℝ ∞ χ) (hKg_cpt : IsCompact K_g)
    (hχ_out : ∀ z, z ∉ K_g → χ z = 0) :
    ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ v : Euc4, ‖v‖ < δ_v →
      ∃ g_inv : Euc4 → Euc4,
        ContDiff ℝ ∞ g_inv ∧
        (∀ z, g_inv (z + χ z • v) = z) ∧
        (∀ z, g_inv z + χ (g_inv z) • v = z) := by
  have hfd_cont : Continuous (fderiv ℝ χ) := hχ_cd.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := hKg_cpt.exists_bound_of_continuousOn hfd_cont.continuousOn
  let M_b : ℝ := max 1 B
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_le : ∀ z : Euc4, ‖fderiv ℝ χ z‖ ≤ M_b := fun z => by
    by_cases hz : z ∈ K_g
    · exact (hB z hz).trans (le_max_right _ _)
    · have hev : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hKg_cpt.isClosed.isOpen_compl.mem_nhds hz) fun w hw => hχ_out w hw
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hMb_pos.le]
  refine ⟨1 / (2 * M_b), by positivity, fun v hv => ?_⟩
  let g : Euc4 → Euc4 := fun z => z + χ z • v
  have hg_cd : ContDiff ℝ ∞ g := contDiff_id.add (hχ_cd.smul contDiff_const)
  have hlip : ∀ z₁ z₂ : Euc4, ‖(χ z₁ • v) - (χ z₂ • v)‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := χ) (s := Set.univ) (C := M_b) (fun x _ => hχ_cd.differentiable (by simp) x)
      (fun x _ => hnorm_le x) convex_univ (mem_univ z₂) (mem_univ z₁)
    rw [Real.norm_eq_abs] at hmv
    have h1 : |χ z₁ - χ z₂| * ‖v‖ ≤ (M_b * ‖z₁ - z₂‖) * (1 / (2 * M_b)) :=
      mul_le_mul hmv hv.le (norm_nonneg v) (by positivity)
    have h2 : (M_b * ‖z₁ - z₂‖) * (1 / (2 * M_b)) = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by field_simp [hMb_pos.ne']
    linarith only [h1, h2]
  have hinj : Function.Injective g := fun z₁ z₂ hEq => by
    have hsub : z₁ - z₂ = (χ z₂ • v) - (χ z₁ • v) :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa [g, add_comm] using hEq)
    have hn : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖(χ z₂ • v) - (χ z₁ • v)‖ := by rw [hsub]
        _ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := hlip z₂ z₁
        _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by rw [norm_sub_rev]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hn, norm_nonneg (z₁ - z₂)]))
  have hsurj : Function.Surjective g := fun y => by
    let T : Euc4 → Euc4 := fun z => y - χ z • v
    have hT_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T :=
      ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => by
        change dist (y - χ z₁ • v) (y - χ z₂ • v) ≤ (1 / 2 : ℝ) * dist z₁ z₂
        rw [dist_eq_norm, dist_eq_norm, show (y - χ z₁ • v) - (y - χ z₂ • v) = (χ z₂ • v) - (χ z₁ • v) by abel]
        exact (hlip z₂ z₁).trans (by rw [norm_sub_rev])⟩
    obtain ⟨z, hz_fix, -, -⟩ := hT_contr.exists_fixedPoint 0 (by simp)
    exact ⟨z, by have h2 := congrArg (fun w => w + χ z • v) hz_fix; simpa [T, g, sub_add_cancel] using h2.symm⟩
  have hfd : ∀ z : Euc4, Function.Bijective (fderiv ℝ g z) := fun z => by
    have hfd_inj : Function.Injective (fderiv ℝ g z) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      have hfd_eq : fderiv ℝ g z ξ = ξ + (fderiv ℝ χ z ξ) • v := by
        have h1 : HasFDerivAt (fun w => χ w • v) ((fderiv ℝ χ z).smulRight v) z :=
          (hχ_cd.differentiable (by simp) z).hasFDerivAt.smul_const v
        have h2 : HasFDerivAt g (ContinuousLinearMap.id ℝ Euc4 + (fderiv ℝ χ z).smulRight v) z :=
          (hasFDerivAt_id z).add h1
        rw [h2.fderiv]; rfl
      rw [hfd_eq] at hξ
      have hneg : ξ = -((fderiv ℝ χ z ξ) • v) := eq_neg_of_add_eq_zero_left hξ
      have hnorm_ξ : ‖ξ‖ ≤ (1 / 2 : ℝ) * ‖ξ‖ := by
        calc ‖ξ‖ = ‖(fderiv ℝ χ z ξ) • v‖ := by conv_lhs => rw [hneg]; exact norm_neg _
          _ = ‖fderiv ℝ χ z ξ‖ * ‖v‖ := norm_smul _ _
          _ ≤ (‖fderiv ℝ χ z‖ * ‖ξ‖) * (1 / (2 * M_b)) :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hv.le (norm_nonneg v) (by positivity)
          _ ≤ (M_b * ‖ξ‖) * (1 / (2 * M_b)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnorm_le z) (norm_nonneg ξ)) (by positivity)
          _ = (1 / 2 : ℝ) * ‖ξ‖ := by field_simp [hMb_pos.ne']
      exact norm_eq_zero.mp (by linarith only [hnorm_ξ, norm_nonneg ξ])
    exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩
  exact exists_global_contDiff_inv_euc4 hg_cd ⟨hinj, hsurj⟩ hfd

private lemma step1_transverse_seam_ne
    {α β : Euc2 → Euc4} {x y : Euc2}
    (hβ_indep : ∀ t : ℝ, β (WithLp.toLp 2 ![y 0, t]) = β y)
    (hβ_diff : DifferentiableAt ℝ β y)
    (htr : IsTransverseAt α β x y) : α x ≠ β y := by
  intro hEq
  have htop := htr hEq
  have hker : fderiv ℝ β y (WithLp.toLp 2 ![0, 1]) = 0 := by
    let e1 : Euc2 := WithLp.toLp 2 ![0, 1]
    let c : ℝ → Euc2 := fun t => y + t • e1
    have hc_deriv : HasDerivAt c e1 (0 : ℝ) := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add y
    have hc0 : c 0 = y := by simp [c]
    have hcomp : HasDerivAt (β ∘ c) (fderiv ℝ β y e1) 0 := by
      have hfd := hβ_diff.hasFDerivAt
      rw [← hc0] at hfd
      simpa [hc0] using hfd.comp_hasDerivAt 0 hc_deriv
    have hconst : β ∘ c = fun _ => β y := funext fun t => by
      have hct : c t = WithLp.toLp 2 ![y 0, y 1 + t] := by ext i; fin_cases i <;> simp [c, e1]
      change β (c t) = β y; rw [hct]; exact hβ_indep (y 1 + t)
    have h0' : HasDerivAt (β ∘ c) 0 0 := by rw [hconst]; exact hasDerivAt_const 0 (β y)
    exact hcomp.unique h0'
  have hne0 : (WithLp.toLp 2 ![0, 1] : Euc2) ≠ 0 := fun h => by
    have := congrArg (fun u : Euc2 => u 1) h; norm_num at this
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker (fderiv ℝ β y).toLinearMap) := by
    have hne_bot : LinearMap.ker (fderiv ℝ β y).toLinearMap ≠ ⊥ := fun h => by
      have hmem : (WithLp.toLp 2 ![0, 1] : Euc2) ∈ LinearMap.ker (fderiv ℝ β y).toLinearMap := LinearMap.mem_ker.mpr hker
      rw [h] at hmem; exact hne0 hmem
    exact Nat.pos_of_ne_zero fun h0 => hne_bot (Submodule.finrank_eq_zero.mp h0)
  have hrank_add := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ β y).toLinearMap
  have hfin2 : Module.finrank ℝ Euc2 = 2 := by simp [Euc2]
  have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  let SA : Submodule ℝ Euc4 := LinearMap.range (fderiv ℝ α x).toLinearMap
  let SB : Submodule ℝ Euc4 := LinearMap.range (fderiv ℝ β y).toLinearMap
  have hrank_b : Module.finrank ℝ SB ≤ 1 := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ β y).toLinearMap) ≤ 1; omega
  have hrank_a : Module.finrank ℝ SA ≤ 2 :=
    (LinearMap.finrank_range_le (fderiv ℝ α x).toLinearMap).trans_eq hfin2
  have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq SA SB
  have htop' : SA ⊔ SB = ⊤ := htop
  rw [htop', finrank_top, hfin4] at hsup_eq
  omega

/-- Single-torus flat-chart bumped translation inside `(-π, π)² × B(0, 1)`:
fixes `M \ V`, `Z_fix`, `step1_surfaceBasisCoreSet S_B`, and `Z_extra` pointwise, while making
all `C i` meet `T_l` in finitely many points, avoiding `Seam l`, and making `P_dp` avoid `T_l`. -/
private lemma step1_torus_single_transverse_relBasis
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus)
    {N : ℕ} (α : Fin N → Euc2 → M) (hα_sm : ∀ i : Fin N, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α i))
    (V Z_fix Z_extra : Set M) (hV_open : IsOpen V) (hZ_closed : IsClosed Z_fix) (hZe_closed : IsClosed Z_extra)
    (hTl_sub_V : S_B.torusMap l '' modelPuncturedTorusCore ⊆ V)
    (hTl_disj_Z : Disjoint (S_B.torusMap l '' modelPuncturedTorusCore) Z_fix)
    (hTl_disj_Ze : Disjoint (S_B.torusMap l '' modelPuncturedTorusCore) Z_extra)
    (P_dp : Set M) (hPdp_fin : P_dp.Finite)
    (hDisj_basis : Disjoint ((⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp) (step1_surfaceBasisCoreSet S_B)) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ V, Φ x = x) ∧
      (∀ x ∈ Z_fix, Φ x = x) ∧
      (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧
      (∀ x ∈ Z_extra, Φ x = x) ∧
      MapsTo Φ V V ∧
      ((Φ '' (⋃ i : Fin N, α i '' ClosedD2)) ∩ (S_B.torusMap l '' modelPuncturedTorusCore)).Finite ∧
      Disjoint (Φ '' (⋃ i : Fin N, α i '' ClosedD2))
        (S_B.baseMap '' (handleToEuc4 '' (punctureSeam S_B.toThickened.genus l ∩
          {q : StandardHandle | (q.2 : Euc2) = 0}))) ∧
      Disjoint (Φ '' P_dp) (S_B.torusMap l '' modelPuncturedTorusCore) := by
  classical
  let g := S_B.toThickened.genus
  let T_l : Set M := S_B.torusMap l '' modelPuncturedTorusCore
  let Seam_l : Set M := S_B.baseMap '' (handleToEuc4 '' (punctureSeam g l ∩ {q : StandardHandle | (q.2 : Euc2) = 0}))
  let A₀ : Set M := (⋃ i : Fin N, α i '' ClosedD2) ∪ P_dp
  have hA₀_cpt : IsCompact A₀ :=
    (isCompact_iUnion fun i => (isCompact_closedBall (0 : Euc2) 1).image (hα_sm i).continuous).union hPdp_fin.isCompact
  have hSeam_cpt : IsCompact Seam_l := by
    have hcl : IsClosed (punctureSeam g l ∩ {q : StandardHandle | (q.2 : Euc2) = 0}) :=
      (isClosed_eq ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const).inter
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hcpt : IsCompact (handleToEuc4 '' (punctureSeam g l ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) :=
      hcl.isCompact.image isEmbedding_handleToEuc4.continuous
    exact hcpt.image_of_continuousOn (S_B.contMDiffOn_baseMap.continuousOn.mono (by
      rintro _ ⟨q, ⟨hq, _⟩, rfl⟩
      exact S_B.base_subset_dom ⟨q, punctureSeam_subset_puncturedDiscBase S_B.genus_pos l hq, rfl⟩))
  have hTor4D_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).prod isClosed_univ
    have hcd : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
      unfold torusThickMap
      refine contDiff_euc2ProdToEuc4.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      · exact (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    exact hcl.isCompact.image hcd
  have hTl_cpt : IsCompact T_l := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hCore_cpt : IsCompact modelPuncturedTorusCore := hcl.isCompact.image (by
      have hEq : (fun p : BoundaryS1 × BoundaryS1 => torusThickMap p.1.1 p.2.1 0) =
          fun p => euc2ProdToEuc4 (p.1.1, p.2.1) := by
        funext p; unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
      rw [hEq]
      exact contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    exact hCore_cpt.image_of_continuousOn
      ((S_B.contMDiffOn_torusMap l).continuousOn.mono fun x hx => S_B.torus_subset_dom l (by
        rcases hx with ⟨p, hp, rfl⟩; exact ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩))
  obtain ⟨W_tor0, _, hWtor0_open, htor_Wtor0, hWtor0_dom, hWtor0_inj, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S_B.isOpen_torusOpenDom l) hTor4D_cpt
      (S_B.torus_subset_dom l) (S_B.contMDiffOn_torusMap l) (S_B.bij_fderiv_torusMap l) (S_B.injOn_torus l)
  let F_l : Euc4 → M := S_B.torusMap l ∘ step1_torusCover4D
  let Z_all : Set M := Z_fix ∪ step1_surfaceBasisCoreSet S_B ∪ Z_extra
  have hZall_cl : IsClosed Z_all :=
    (hZ_closed.union (step1_isCompact_surfaceBasisCoreSet S_B).isClosed).union hZe_closed
  let U_sq : Set Euc4 :=
    {z : Euc4 | |(euc4ToEuc2Prod z).1 0| < Real.pi ∧ |(euc4ToEuc2Prod z).1 1| < Real.pi ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUsq_open : IsOpen U_sq := by
    have h0 : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4FstCLM.continuous
    have h1 : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous
    exact (isOpen_lt h0.abs continuous_const).inter
      ((isOpen_lt h1.abs continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let U_dom : Set Euc4 := U_sq ∩ step1_torusCover4D ⁻¹' W_tor0
  have hUdom_open : IsOpen U_dom := hUsq_open.inter (hWtor0_open.preimage step1_contDiff_torusCover4D.continuous)
  have hFl_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_l U_dom :=
    (S_B.contMDiffOn_torusMap l).comp step1_contDiff_torusCover4D.contMDiff.contMDiffOn fun _ hz => hWtor0_dom hz.2
  have hFl_bij : ∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_l z) ∘ F_l) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_l z) ∘ S_B.torusMap l) (step1_torusCover4D z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_l z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (step1_torusCover4D z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds (hWtor0_dom hz.2)))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_l z) ∘ S_B.torusMap l) (step1_torusCover4D z) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_l z) ∘ S_B.torusMap l) ∘ step1_torusCover4D) z)
    rw [fderiv_comp z hT_diff (step1_contDiff_torusCover4D.differentiable (by simp) z)]
    have hzv : ‖(euc4ToEuc2Prod z).2‖ < 1 := hz.1.2.2
    exact (S_B.bij_fderiv_torusMap l _ (hWtor0_dom hz.2)).comp (step1_torusCover4D_bijective_fderiv (by linarith))
  have hFl_inj : Set.InjOn F_l U_dom := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 : step1_torusCover4D z₁ = step1_torusCover4D z₂ := hWtor0_inj hz₁.2 hz₂.2 hEq
    have hinv1 := torusThickInv_leftInverse
      (show ‖rotAngle2D ((euc4ToEuc2Prod z₁).1 0) torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
      (show ‖rotAngle2D ((euc4ToEuc2Prod z₁).1 1) torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
      hz₁.1.2.2.le
    have hinv2 := torusThickInv_leftInverse
      (show ‖rotAngle2D ((euc4ToEuc2Prod z₂).1 0) torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
      (show ‖rotAngle2D ((euc4ToEuc2Prod z₂).1 1) torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
      hz₂.1.2.2.le
    have h0eq : rotAngle2D ((euc4ToEuc2Prod z₁).1 0) torusBaseE0 = rotAngle2D ((euc4ToEuc2Prod z₂).1 0) torusBaseE0 := by
      have := congrArg torusThickInvTheta h1; unfold step1_torusCover4D at this; rwa [hinv1.1, hinv2.1] at this
    have h1eq : rotAngle2D ((euc4ToEuc2Prod z₁).1 1) torusBaseE0 = rotAngle2D ((euc4ToEuc2Prod z₂).1 1) torusBaseE0 := by
      have := congrArg torusThickInvPhi h1; unfold step1_torusCover4D at this; rwa [hinv1.2.1, hinv2.2.1] at this
    have hveq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      have := congrArg torusThickInvV h1; unfold step1_torusCover4D at this; rwa [hinv1.2.2, hinv2.2.2] at this
    have hx0 := step1_rotAngle2D_inj_Ioo ⟨(abs_lt.mp hz₁.1.1).1.le, (abs_lt.mp hz₁.1.1).2.le⟩ (abs_lt.mp hz₂.1.1) h0eq
    have hx1 := step1_rotAngle2D_inj_Ioo ⟨(abs_lt.mp hz₁.1.2.1).1.le, (abs_lt.mp hz₁.1.2.1).2.le⟩ (abs_lt.mp hz₂.1.2.1) h1eq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    apply congrArg euc2ProdToEuc4; refine Prod.ext ?_ hveq
    ext i; fin_cases i; exact hx0; exact hx1
  let U_l : Set Euc4 := U_dom ∩ F_l ⁻¹' (V \ Z_all)
  have hUl_open : IsOpen U_l := hFl_cd.continuousOn.isOpen_inter_preimage hUdom_open (hV_open.sdiff hZall_cl)
  let K_dom : Set Euc4 := euc2ProdToEuc4 '' (step1_torusAngleDom ×ˢ {(0 : Euc2)})
  have hKdom_cpt : IsCompact K_dom := (step1_isCompact_torusAngleDom.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKdom_Tl : ∀ z ∈ K_dom, F_l z ∈ T_l := fun z hz => by
    rcases hz with ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    let θu : BoundaryS1 := ⟨rotAngle2D (u 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φu : BoundaryS1 := ⟨rotAngle2D (u 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨_, ⟨(θu, φu), hu.2, rfl⟩, by simp [F_l, step1_torusCover4D, θu, φu]⟩
  have hFl_cont_Kdom : ContinuousOn F_l K_dom := by
    refine (S_B.contMDiffOn_torusMap l).continuousOn.comp step1_contDiff_torusCover4D.continuous.continuousOn fun z hz => ?_
    rcases hz with ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    let θu : BoundaryS1 := ⟨rotAngle2D (u 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φu : BoundaryS1 := ⟨rotAngle2D (u 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact S_B.torus_subset_dom l ⟨((θu, φu), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu.2, trivial⟩,
      by simp [step1_torusCover4D, θu, φu]⟩
  let K_hits : Set Euc4 := K_dom ∩ F_l ⁻¹' (A₀ ∪ Seam_l)
  have hKhits_cpt : IsCompact K_hits :=
    hKdom_cpt.of_isClosed_subset (hFl_cont_Kdom.preimage_isClosed_of_isClosed hKdom_cpt.isClosed (hA₀_cpt.union hSeam_cpt).isClosed)
      (fun _ h => h.1)
  have hSeam_disj_basis : Disjoint Seam_l (step1_surfaceBasisCoreSet S_B) := by
    rw [Set.disjoint_left]; rintro y ⟨_, ⟨q, ⟨hq_s, hq0⟩, rfl⟩, rfl⟩ hb
    have hq' : ‖(q.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hq_s
    let θ_s : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
        inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne'])⟩
    let pa : attachingRegion := ⟨(boundaryS1ToD2 θ_s, q.2), θ_s.2⟩
    have hp_eq : punctureSeamMap g S_B.genus_pos l pa = q := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change punctureCenter g l + punctureRadius g • ((punctureRadius g)⁻¹ • (q.1.1 - punctureCenter g l)) = q.1.1
      rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
    have hgl := S_B.seam_glue l pa; rw [hp_eq] at hgl
    rcases mem_iUnion.mp hb with ⟨l', hl'⟩
    rcases mem_iUnion.mp hl' with ⟨side, ⟨r, hEq⟩⟩
    let hsp := S_B.seamParam l ⟨pa.1.1.1, pa.2⟩
    have htor_s : torusThickMap hsp.1.1.1 hsp.1.2.1 0 ∈ modelPuncturedTorus4D :=
      ⟨(hsp.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨le_of_eq hsp.2.symm, trivial⟩, rfl⟩
    have hgl0 : S_B.baseMap (handleToEuc4 q) = S_B.torusMap l (torusThickMap hsp.1.1.1 hsp.1.2.1 0) := by
      rw [hgl]; change S_B.torusMap l (torusThickMap hsp.1.1.1 hsp.1.2.1 q.2.1) = _
      have hq0' : (q.2 : Euc2) = 0 := hq0; rw [hq0']
    have hll : l' = l := by
      by_contra hne
      exact Set.disjoint_left.mp (S_B.torus_pw_disjoint hne) ⟨_, basisCoreModelPoint_mem side r, hEq⟩
        ⟨_, htor_s, hgl0.symm⟩
    subst l'
    have htm := S_B.injOn_torus l (basisCoreModelPoint_mem side r) htor_s (hEq.trans hgl0)
    have hinv1 := basisCoreModelPoint_inv side r
    have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp hsp.1.1.2)
      (mem_sphere_zero_iff_norm.mp hsp.1.2.2) (by rw [norm_zero]; exact zero_le_one)
    have hdist2 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      have hsub : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
        ext i; fin_cases i <;> norm_num [torusAntiE0, torusBaseE0]
      rw [hsub, norm_smul, norm_torusBaseE0, Real.norm_eq_abs]; norm_num
    have hbd : ‖(hsp.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(hsp.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := hsp.2
    cases side
    · have hφ : (hsp.1.2 : Euc2) = torusAntiE0 := by
        have := congrArg torusThickInvPhi htm; rw [hinv1.2.1, hinv2.2.1] at this; exact this.symm
      rw [hφ, hdist2] at hbd; nlinarith [sq_nonneg ‖(hsp.1.1 : Euc2) - torusBaseE0‖]
    · have hθ : (hsp.1.1 : Euc2) = torusAntiE0 := by
        have := congrArg torusThickInvTheta htm; rw [hinv1.1, hinv2.1] at this; exact this.symm
      rw [hθ, hdist2] at hbd; nlinarith [sq_nonneg ‖(hsp.1.2 : Euc2) - torusBaseE0‖]
  have hKhits_sub : K_hits ⊆ U_l := fun z ⟨hzK, hzAS⟩ => by
    have hzTl : F_l z ∈ T_l := hKdom_Tl z hzK
    have hzNotBasis : F_l z ∉ step1_surfaceBasisCoreSet S_B := by
      rcases hzAS with hA | hS
      · exact Set.disjoint_left.mp hDisj_basis hA
      · exact Set.disjoint_left.mp hSeam_disj_basis hS
    rcases hzK with ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    let θu : BoundaryS1 := ⟨rotAngle2D (u 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φu : BoundaryS1 := ⟨rotAngle2D (u 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have h0_lt : |u 0| < Real.pi := by
      refine lt_of_le_of_ne (abs_le.mpr hu.1.1) fun hEq => hzNotBasis ?_
      have hrot : rotAngle2D (u 0) torusBaseE0 = torusAntiE0 := by
        rcases eq_or_eq_neg_of_abs_eq hEq with h | h <;>
          (ext i; fin_cases i <;> simp [h, rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_pi, Real.sin_pi])
      refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨true, (φu, ⟨0, ⟨le_rfl, zero_le_one⟩⟩), ?_⟩⟩
      unfold basisCoreTransport; simp [F_l, step1_torusCover4D, basisCoreModelPoint, basisCoreAngles, basisCoreAntipode, hrot, φu]
    have h1_lt : |u 1| < Real.pi := by
      refine lt_of_le_of_ne (abs_le.mpr hu.1.2) fun hEq => hzNotBasis ?_
      have hrot : rotAngle2D (u 1) torusBaseE0 = torusAntiE0 := by
        rcases eq_or_eq_neg_of_abs_eq hEq with h | h <;>
          (ext i; fin_cases i <;> simp [h, rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_pi, Real.sin_pi])
      refine mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨false, (θu, ⟨0, ⟨le_rfl, zero_le_one⟩⟩), ?_⟩⟩
      unfold basisCoreTransport; simp [F_l, step1_torusCover4D, basisCoreModelPoint, basisCoreAngles, basisCoreAntipode, hrot, θu]
    refine ⟨⟨⟨by simpa using h0_lt, by simpa using h1_lt, by simp⟩,
      htor_Wtor0 ⟨((θu, φu), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hu.2, trivial⟩, by simp [step1_torusCover4D, θu, φu]⟩⟩,
      hTl_sub_V hzTl, ?_⟩
    rintro ((hZ | hB) | hZe)
    · exact Set.disjoint_left.mp hTl_disj_Z hzTl hZ
    · exact hzNotBasis hB
    · exact Set.disjoint_left.mp hTl_disj_Ze hzTl hZe
  obtain ⟨W_l, inv_l, hWl_open, hKhits_Wl, hWl_Ul, _, hFWl_open, hinvl_cd, hleftl, hrightl⟩ :=
    exists_open_diffeo_of_compact_injOn hUl_open hKhits_cpt hKhits_sub
      (hFl_cd.mono inter_subset_left) (fun z hz => hFl_bij z hz.1)
      (Set.InjOn.mono (hKhits_sub.trans inter_subset_left) hFl_inj)
  have hCov : ∀ z : Euc4, ∃ r > 0, z ∈ K_hits → Metric.closedBall z r ⊆ W_l := fun z => by
    by_cases hz : z ∈ K_hits
    · obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hWl_open z (hKhits_Wl hz)
      exact ⟨r / 2, half_pos hr0, fun _ => (Metric.closedBall_subset_ball (by linarith)).trans hr_sub⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hz⟩
  choose r_cov hr_cov_pos hr_cov_sub using hCov
  obtain ⟨s_fin, hs_mem, hs_cov⟩ := hKhits_cpt.elim_nhds_subcover (fun z : Euc4 => Metric.ball z (r_cov z / 6))
    (fun z _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (div_pos (hr_cov_pos z) (by norm_num))))
  let χ : Euc4 → ℝ := fun z => 1 - ∏ k ∈ s_fin, (1 - boxBump4D k (r_cov k) z)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hprod_cd : ∀ t : Finset Euc4, ContDiff ℝ ∞ (fun z => ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z)) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have heq : (fun z => ∏ k ∈ insert a s, (1 - boxBump4D k (r_cov k) z)) =
            fun z => (1 - boxBump4D a (r_cov a) z) * ∏ k ∈ s, (1 - boxBump4D k (r_cov k) z) :=
          funext fun z => Finset.prod_insert ha
        rw [heq]; exact (contDiff_const.sub (contDiff_boxBump4D a (r_cov a))).mul ih
    exact contDiff_const.sub (hprod_cd s_fin)
  let K_g : Set Euc4 := ⋃ k ∈ s_fin, Metric.closedBall k (r_cov k)
  have hKg_cpt : IsCompact K_g := s_fin.isCompact_biUnion fun k _ => isCompact_closedBall _ _
  have hKg_sub : K_g ⊆ W_l := iUnion₂_subset fun k hk => hr_cov_sub k (hs_mem k hk)
  have hχ_out : ∀ z, z ∉ K_g → χ z = 0 := fun z hz => by
    have hprod : ∏ k ∈ s_fin, (1 - boxBump4D k (r_cov k) z) = 1 :=
      Finset.prod_eq_one fun k hk => by
        rw [boxBump4D_eq_zero_of_not_mem_ball (hr_cov_pos k) fun hb =>
          hz (mem_biUnion hk (Metric.ball_subset_closedBall hb)), sub_zero]
    dsimp only [χ]; rw [hprod]; ring
  let B_core : Set Euc4 := ⋃ k ∈ s_fin, Metric.ball k (r_cov k / 6)
  have hBcore_open : IsOpen B_core := isOpen_biUnion fun k _ => Metric.isOpen_ball
  have hKhits_Bcore : K_hits ⊆ B_core := hs_cov
  have hχ_one_core : ∀ z ∈ B_core, χ z = 1 := fun z hz => by
    rcases mem_iUnion₂.mp hz with ⟨k, hk, hzk⟩
    have hbox : boxBump4D k (r_cov k) z = 1 := boxBump4D_eq_one_on_core (hr_cov_pos k) fun i => by
      have hdist : ‖z - k‖ < r_cov k / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hzk
      have hcoord : |z i - k i| ≤ ‖z - k‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - k) i
      linarith
    have hprod : ∏ j ∈ s_fin, (1 - boxBump4D j (r_cov j) z) = 0 := Finset.prod_eq_zero hk (by rw [hbox, sub_self])
    dsimp only [χ]; rw [hprod]; ring
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have hfactor : ∀ k ∈ s_fin, 0 ≤ 1 - boxBump4D k (r_cov k) z ∧ 1 - boxBump4D k (r_cov k) z ≤ 1 := fun k _ => by
      have hb0 : 0 ≤ boxBump4D k (r_cov k) z := by
        unfold boxBump4D
        exact mul_nonneg (mul_nonneg (mul_nonneg (smoothBoxBump1D_bounds _ _ _).1 (smoothBoxBump1D_bounds _ _ _).1)
          (smoothBoxBump1D_bounds _ _ _).1) (smoothBoxBump1D_bounds _ _ _).1
      have hb1 : boxBump4D k (r_cov k) z ≤ 1 := by
        unfold boxBump4D
        have h0 := smoothBoxBump1D_bounds (k 0 - r_cov k / 2) (k 0 + r_cov k / 2) (z 0)
        have h1 := smoothBoxBump1D_bounds (k 1 - r_cov k / 2) (k 1 + r_cov k / 2) (z 1)
        have h2 := smoothBoxBump1D_bounds (k 2 - r_cov k / 2) (k 2 + r_cov k / 2) (z 2)
        have h3 := smoothBoxBump1D_bounds (k 3 - r_cov k / 2) (k 3 + r_cov k / 2) (z 3)
        have hm01 : smoothBoxBump1D (k 0 - r_cov k / 2) (k 0 + r_cov k / 2) (z 0) *
            smoothBoxBump1D (k 1 - r_cov k / 2) (k 1 + r_cov k / 2) (z 1) ≤ 1 := by nlinarith
        have hm23 : smoothBoxBump1D (k 2 - r_cov k / 2) (k 2 + r_cov k / 2) (z 2) *
            smoothBoxBump1D (k 3 - r_cov k / 2) (k 3 + r_cov k / 2) (z 3) ≤ 1 := by nlinarith
        nlinarith [mul_nonneg h0.1 h1.1, mul_nonneg h2.1 h3.1]
      exact ⟨by linarith, by linarith⟩
    have hp01 : ∀ t : Finset Euc4, (∀ k ∈ t, 0 ≤ 1 - boxBump4D k (r_cov k) z ∧ 1 - boxBump4D k (r_cov k) z ≤ 1) →
        0 ≤ ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z) ∧ ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z) ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hf; rw [Finset.prod_insert ha]
        have ha' := hf a (Finset.mem_insert_self a s)
        have hs' := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
        exact ⟨mul_nonneg ha'.1 hs'.1, by nlinarith⟩
    have ⟨hp0, hp1⟩ := hp01 s_fin hfactor
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  -- Every `z ∈ W_l` with `F_l z ∈ T_l` lies in `K_dom`!
  have hWl_Tl_Kdom : ∀ z ∈ W_l, F_l z ∈ T_l → z ∈ K_dom := fun z hzW hzT => by
    rcases hzT with ⟨_, ⟨⟨θ, φ⟩, hθφ, rfl⟩, hEq⟩
    have h1 := hWtor0_inj (hWl_Ul hzW).1.2 (htor_Wtor0 ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hθφ, trivial⟩, rfl⟩) hEq.symm
    have hinv1 := torusThickInv_leftInverse
      (show ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
      (show ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
      (hWl_Ul hzW).1.1.2.2.le
    have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (by rw [norm_zero]; exact zero_le_one)
    have h0eq : rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0 = θ.1 := by
      have := congrArg torusThickInvTheta h1; unfold step1_torusCover4D at this; rwa [hinv1.1, hinv2.1] at this
    have h1eq : rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 = φ.1 := by
      have := congrArg torusThickInvPhi h1; unfold step1_torusCover4D at this; rwa [hinv1.2.1, hinv2.2.1] at this
    have hv0 : (euc4ToEuc2Prod z).2 = 0 := by
      have := congrArg torusThickInvV h1; unfold step1_torusCover4D at this; rwa [hinv1.2.2, hinv2.2.2] at this
    refine ⟨((euc4ToEuc2Prod z).1, 0), ⟨⟨⟨⟨(abs_lt.mp (hWl_Ul hzW).1.1.1).1.le, (abs_lt.mp (hWl_Ul hzW).1.1.1).2.le⟩,
      ⟨(abs_lt.mp (hWl_Ul hzW).1.1.2.1).1.le, (abs_lt.mp (hWl_Ul hzW).1.1.2.1).2.le⟩⟩, by
        change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((euc4ToEuc2Prod z).1 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ((euc4ToEuc2Prod z).1 1) torusBaseE0 - torusBaseE0‖ ^ 2
        rw [h0eq, h1eq]; exact hθφ⟩, rfl⟩, by rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
  -- Clearance on `K_trans := (K_g \ B_core) ∩ F_l⁻¹(A₀)`: `K_trans ⊆ W_l ∩ F_l⁻¹(T_lᶜ)`!
  let K_trans : Set Euc4 := (K_g \ B_core) ∩ F_l ⁻¹' A₀
  have hKtrans_cpt : IsCompact K_trans :=
    (hKg_cpt.diff hBcore_open).of_isClosed_subset
      ((hFl_cd.continuousOn.mono ((sdiff_subset.trans hKg_sub).trans (hWl_Ul.trans inter_subset_left))).preimage_isClosed_of_isClosed
        (hKg_cpt.diff hBcore_open).isClosed hA₀_cpt.isClosed) inter_subset_left
  have hKtrans_sub : K_trans ⊆ W_l ∩ F_l ⁻¹' T_lᶜ := fun z ⟨⟨hzKg, hznotB⟩, hzA⟩ =>
    ⟨hKg_sub hzKg, fun hzT => hznotB (hKhits_Bcore ⟨hWl_Tl_Kdom z (hKg_sub hzKg) hzT, Or.inl hzA⟩)⟩
  have hWl_noT_open : IsOpen (W_l ∩ F_l ⁻¹' T_lᶜ) :=
    (hFl_cd.continuousOn.mono (hWl_Ul.trans inter_subset_left)).isOpen_inter_preimage hWl_open hTl_cpt.isClosed.isOpen_compl
  obtain ⟨r_clear, hrclear_pos, hrclear_sub⟩ := hKtrans_cpt.exists_thickening_subset_open hWl_noT_open hKtrans_sub
  obtain ⟨δ_v, hδv_pos, hδv_diffeo⟩ := step1_bump_shift_is_diffeo hχ_cd hKg_cpt hχ_out
  let ε_v : ℝ := min δ_v (r_clear / 2)
  have hεv_pos : 0 < ε_v := lt_min hδv_pos (half_pos hrclear_pos)
  -- Apply `exists_small_translation_transverse_fin` in `Euc4` against `{u ∈ (-π, π)² | (u, 0)}` AND `inv_l ∘ S_B.baseMap ∘ step1_seamZero g l`!
  let P_dp_in : Set M := {p ∈ P_dp | p ∈ F_l '' W_l}
  have hPdpin_fin : P_dp_in.Finite := hPdp_fin.subset (by exact fun _ h => h.1)
  let _ : Fintype P_dp_in := hPdpin_fin.fintype
  let A_f := Fin N ⊕ P_dp_in
  let B_f := Bool
  let eAf := Fintype.equivFin A_f
  let eBf := Fintype.equivFin B_f
  let U_sq2 : Set Euc2 := {u : Euc2 | |u 0| < Real.pi ∧ |u 1| < Real.pi}
  have hUsq2_open : IsOpen U_sq2 :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let U_seam : Set Euc2 := (S_B.baseMap ∘ step1_seamZero g l) ⁻¹' (F_l '' W_l) ∩
    step1_seamZero g l ⁻¹' S_B.baseOpenDom
  have hUseam_open : IsOpen U_seam := by
    have hsb : IsOpen (step1_seamZero g l ⁻¹' S_B.baseOpenDom) :=
      S_B.isOpen_baseOpenDom.preimage (step1_contDiff_seamZero g l).continuous
    have hcd : ContinuousOn (S_B.baseMap ∘ step1_seamZero g l) (step1_seamZero g l ⁻¹' S_B.baseOpenDom) :=
      S_B.contMDiffOn_baseMap.continuousOn.comp (step1_contDiff_seamZero g l).continuous.continuousOn fun _ hx => hx
    simpa [U_seam, inter_comm] using hcd.isOpen_inter_preimage hsb hFWl_open
  let U₁ : Fin (Fintype.card A_f) → Set Euc2 := fun idx =>
    match eAf.symm idx with
    | Sum.inl i => (α i) ⁻¹' (F_l '' W_l)
    | Sum.inr _ => Set.univ
  let f₁ : Fin (Fintype.card A_f) → Euc2 → Euc4 := fun idx =>
    match eAf.symm idx with
    | Sum.inl i => inv_l ∘ α i
    | Sum.inr p => fun _ => inv_l p.1
  let U₂ : Fin (Fintype.card B_f) → Set Euc2 := fun idx =>
    match eBf.symm idx with
    | false => U_sq2
    | true => U_seam
  let f₂ : Fin (Fintype.card B_f) → Euc2 → Euc4 := fun idx =>
    match eBf.symm idx with
    | false => fun u => euc2ProdToEuc4 (u, 0)
    | true => inv_l ∘ (S_B.baseMap ∘ step1_seamZero g l)
  obtain ⟨v, hv_lt, hv_tr⟩ := exists_small_translation_transverse_fin (by omega : 2 + 2 = 4)
    (U₁ := U₁) (U₂ := U₂) (f₁ := f₁) (f₂ := f₂)
    (fun idx => by
      dsimp [U₁]; cases h : eAf.symm idx with
      | inl i => exact hFWl_open.preimage (hα_sm i).continuous
      | inr _ => exact isOpen_univ)
    (fun idx => by dsimp [U₂]; cases eBf.symm idx; exact hUsq2_open; exact hUseam_open)
    (fun idx => by
      dsimp [U₁, f₁]; cases h : eAf.symm idx with
      | inl i =>
        have hcd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_l ∘ α i) (α i ⁻¹' (F_l '' W_l)) :=
          hinvl_cd.comp (hα_sm i).contMDiffOn (fun _ hx => hx)
        exact (contMDiffOn_iff_contDiffOn.mp hcd).differentiableOn (by simp)
      | inr _ => exact differentiableOn_const _)
    (fun idx => by
      dsimp [U₂, f₂]; cases eBf.symm idx
      · exact fun u _ => (euc2ProdToEuc4CLM.differentiableAt.comp u
          (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc2)))).differentiableWithinAt
      · have hcd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_l ∘ (S_B.baseMap ∘ step1_seamZero g l)) U_seam :=
          hinvl_cd.comp ((S_B.contMDiffOn_baseMap.comp (step1_contDiff_seamZero g l).contMDiff.contMDiffOn
            fun _ hx => hx.2)) fun _ hx => hx.1
        exact (contMDiffOn_iff_contDiffOn.mp hcd).differentiableOn (by simp))
    hεv_pos
  obtain ⟨g_inv, hginv_cd, hgl, hgr⟩ := hδv_diffeo v (hv_lt.trans_le (min_le_left _ _))
  let Φ_sub := SmoothDiffeo4D.ofOpenEmb hWl_open hKg_cpt hKg_sub hFWl_open
    (hFl_cd.mono (hWl_Ul.trans inter_subset_left)) hinvl_cd hleftl hrightl
    (fun z => z + χ z • v) g_inv (contDiff_id.add (hχ_cd.smul contDiff_const)) hginv_cd hgl hgr
    (fun z hz => by rw [hχ_out z hz, zero_smul, add_zero])
  let Φ : SmoothDiffeo4D M := Φ_sub.1
  have hFKg_sub : F_l '' K_g ⊆ V \ Z_all := by
    rintro _ ⟨z, hz, rfl⟩; exact (hWl_Ul (hKg_sub hz)).2
  have hΦ_out : ∀ x ∉ F_l '' K_g, Φ x = x := Φ_sub.2.2.2
  have hΦ_Vout : ∀ x ∉ V, Φ x = x := fun x hx => hΦ_out x fun h => hx (hFKg_sub h).1
  have hΦ_Z : ∀ x ∈ Z_fix, Φ x = x := fun x hx => hΦ_out x fun h => (hFKg_sub h).2 (Or.inl (Or.inl hx))
  have hΦ_B : ∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x := fun x hx => hΦ_out x fun h => (hFKg_sub h).2 (Or.inl (Or.inr hx))
  have hΦ_Ze : ∀ x ∈ Z_extra, Φ x = x := fun x hx => hΦ_out x fun h => (hFKg_sub h).2 (Or.inr hx)
  have hΦ_V : MapsTo Φ V V := fun x hx => by
    by_contra hnot; have he := Φ.injective (hΦ_Vout (Φ x) hnot); exact hnot (he.symm ▸ hx)
  -- Characterize any `x ∈ A₀` with `Φ x ∈ T_l`!
  have hHit : ∀ x ∈ A₀, Φ x ∈ T_l →
      ∃ z ∈ B_core, z ∈ W_l ∧ F_l z = x ∧ Φ x = F_l (z + v) ∧ z + v ∈ W_l ∧
        (euc4ToEuc2Prod (z + v)).2 = 0 ∧ (euc4ToEuc2Prod (z + v)).1 ∈ U_sq2 := fun x hxA hyT => by
    by_cases hxK : x ∈ F_l '' K_g
    · rcases hxK with ⟨z, hzKg, rfl⟩
      have hzW : z ∈ W_l := hKg_sub hzKg
      have hΦz : Φ (F_l z) = F_l (z + χ z • v) := Φ_sub.2.1 z hzW
      have hz_img_W : z + χ z • v ∈ W_l := by
        by_contra hnot
        have hnotK : z + χ z • v ∉ K_g := fun h => hnot (hKg_sub h)
        have h1 : (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v := by rw [hχ_out _ hnotK, zero_smul, add_zero]
        have h2 := congrArg g_inv h1; rw [hgl, hgl] at h2
        exact hnot (h2.symm ▸ hzW)
      rw [hΦz] at hyT
      have hzB : z ∈ B_core := by
        by_contra hznotB
        have hmem_th : z + χ z • v ∈ Metric.thickening r_clear K_trans := by
          refine Metric.mem_thickening_iff.mpr ⟨z, ⟨⟨hzKg, hznotB⟩, hxA⟩, ?_⟩
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hv_rc : ‖v‖ < r_clear / 2 := hv_lt.trans_le (min_le_right _ _)
          have hχ1 : |χ z| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_bounds z).1], (hχ_bounds z).2⟩
          nlinarith [norm_nonneg v, hrclear_pos]
        exact (hrclear_sub hmem_th).2 hyT
      have hχ1 : χ z = 1 := hχ_one_core z hzB
      rw [hχ1, one_smul] at hΦz hz_img_W hyT
      have hkd := hWl_Tl_Kdom (z + v) hz_img_W hyT
      have hv0 : (euc4ToEuc2Prod (z + v)).2 = 0 := by
        rcases hkd with ⟨⟨u, w⟩, ⟨_, hw⟩, hEq⟩
        have hw0 : w = 0 := hw; subst hw0; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨z, hzB, hzW, rfl, hΦz, hz_img_W, hv0, (hWl_Ul hz_img_W).1.1.1, (hWl_Ul hz_img_W).1.1.2.1⟩
    · rw [hΦ_out x hxK] at hyT
      rcases hyT with ⟨_, ⟨⟨θ, φ⟩, hθφ, rfl⟩, hEq⟩
      obtain ⟨a, ha, hθ⟩ := step1_torus_principal_angle θ
      obtain ⟨c, hc, hφ⟩ := step1_torus_principal_angle φ
      let z0 : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![a, c], 0)
      have hz0_eq : F_l z0 = x := by
        change S_B.torusMap l (torusThickMap (rotAngle2D a torusBaseE0) (rotAngle2D c torusBaseE0) 0) = x
        rw [hθ, hφ]; exact hEq
      have hz0_Kh : z0 ∈ K_hits :=
        ⟨⟨(WithLp.toLp 2 ![a, c], 0), ⟨⟨⟨ha, hc⟩, by
          change (1 / 16 : ℝ) ≤ ‖rotAngle2D a torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D c torusBaseE0 - torusBaseE0‖ ^ 2
          rw [hθ, hφ]; exact hθφ⟩, rfl⟩, rfl⟩, Or.inl (hz0_eq.symm ▸ hxA)⟩
      have hz0_Kg : z0 ∈ K_g := by
        rcases mem_iUnion₂.mp (hKhits_Bcore hz0_Kh) with ⟨k, hk, hzk⟩
        exact mem_biUnion hk (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr_cov_pos k]) hzk))
      exact absurd ⟨z0, hz0_Kg, hz0_eq⟩ hxK
  refine ⟨Φ, hΦ_Vout, hΦ_Z, hΦ_B, hΦ_Ze, hΦ_V, ?_, ?_, ?_⟩
  · -- Finiteness of `(Φ '' ⋃ i, range (C i).disc.core) ∩ T_l`!
    let K_u2 : Set Euc2 := euc4FstCLM '' ((fun z => z + χ z • v) '' K_g)
    have hKu2_cpt : IsCompact K_u2 :=
      (hKg_cpt.image (continuous_id.add (hχ_cd.continuous.smul continuous_const))).image euc4FstCLM.continuous
    have hKu2_sub : K_u2 ⊆ U_sq2 := by
      rintro _ ⟨_, ⟨z, hzKg, rfl⟩, rfl⟩
      have hz_img_W : z + χ z • v ∈ W_l := by
        by_contra hnot
        have hnotK : z + χ z • v ∉ K_g := fun h => hnot (hKg_sub h)
        have h1 : (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v := by rw [hχ_out _ hnotK, zero_smul, add_zero]
        have h2 := congrArg g_inv h1; rw [hgl, hgl] at h2
        exact hnot (h2.symm ▸ hKg_sub hzKg)
      exact ⟨(hWl_Ul hz_img_W).1.1.1, (hWl_Ul hz_img_W).1.1.2.1⟩
    have hFin_i : ∀ i : Fin N, (Φ '' (α i '' ClosedD2) ∩ T_l).Finite := fun i => by
      let K_x : Set Euc2 := ClosedD2 ∩ (α i) ⁻¹' (F_l '' K_g)
      have hKx_cpt : IsCompact K_x :=
        (isCompact_closedBall (0 : Euc2) 1).inter_right
          ((hKg_cpt.image_of_continuousOn (hFl_cd.continuousOn.mono (hKg_sub.trans (hWl_Ul.trans inter_subset_left)))).isClosed.preimage
            (hα_sm i).continuous)
      have hKx_sub : K_x ⊆ U₁ (eAf (Sum.inl i)) := fun x hx => by
        simp only [U₁, Equiv.symm_apply_apply]; exact image_mono hKg_sub hx.2
      have hU1_open : IsOpen (U₁ (eAf (Sum.inl i))) := by
        simp only [U₁, Equiv.symm_apply_apply]; exact hFWl_open.preimage (hα_sm i).continuous
      have hf1_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun x => inv_l (α i x) + v) (U₁ (eAf (Sum.inl i))) := by
        have h1 : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_l ∘ α i) (U₁ (eAf (Sum.inl i))) :=
          hinvl_cd.comp (hα_sm i).contMDiffOn (fun _ hx => by simpa [U₁] using hx)
        exact ((contMDiffOn_iff_contDiffOn.mp h1).add contDiffOn_const).contMDiffOn
      have hf2_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) U_sq2 :=
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      have hFin_p := finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
        hKx_cpt hU1_open hKx_sub hf1_cd hKu2_cpt hUsq2_open hKu2_sub hf2_cd (fun x hx u hu hEq => by
          have htr := hv_tr (eAf (Sum.inl i)) (eBf false) x (hKx_sub hx) u (by simpa [U₂] using hKu2_sub hu)
          have htr' : IsTransverseAt (fun y => inv_l (α i y) + v) (fun w => euc2ProdToEuc4 (w, 0)) x u := by
            simpa [f₁, f₂] using htr
          exact htr' hEq)
      refine (hFin_p.image (fun p => Φ (α i p.1))).subset ?_
      rintro y ⟨⟨_, ⟨x, hxD, rfl⟩, rfl⟩, hyT⟩
      have hxA : α i x ∈ A₀ := Or.inl (mem_iUnion.mpr ⟨i, ⟨x, hxD, rfl⟩⟩)
      obtain ⟨z, hzB, hzW, hzEq, hΦz, _, hv0, _⟩ := hHit _ hxA hyT
      have hzKg : z ∈ K_g := by
        rcases mem_iUnion₂.mp hzB with ⟨k, hk, hzk⟩
        exact mem_biUnion hk (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr_cov_pos k]) hzk))
      refine ⟨(x, (euc4ToEuc2Prod (z + v)).1), ⟨⟨hxD, ⟨z, hzKg, hzEq⟩⟩,
        ⟨z + χ z • v, ⟨z, hzKg, rfl⟩, by rw [hχ_one_core z hzB, one_smul]; rfl⟩, ?_⟩, rfl⟩
      rw [← hzEq, hleftl z hzW, ← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]
    refine (Set.finite_iUnion hFin_i).subset ?_
    rintro y ⟨⟨_, hx, rfl⟩, hyT⟩
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, ⟨_, hi, rfl⟩, hyT⟩
  · -- Disjointness from `Seam_l`!
    rw [Set.disjoint_left]; rintro y ⟨_, hx, rfl⟩ hyS
    rcases mem_iUnion.mp hx with ⟨i, ⟨x, hxD, rfl⟩⟩
    have hyT : Φ (α i x) ∈ T_l := by
      rcases hyS with ⟨_, ⟨q, ⟨hq_s, hq0⟩, rfl⟩, hSEq⟩
      have hq' : ‖(q.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hq_s
      let θ_s : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
          inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne'])⟩
      let pa : attachingRegion := ⟨(boundaryS1ToD2 θ_s, q.2), θ_s.2⟩
      have hp_eq : punctureSeamMap g S_B.genus_pos l pa = q := by
        refine Prod.ext (Subtype.ext ?_) rfl
        change punctureCenter g l + punctureRadius g • ((punctureRadius g)⁻¹ • (q.1.1 - punctureCenter g l)) = q.1.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
      have hgl := S_B.seam_glue l pa; rw [hp_eq] at hgl
      rw [← hSEq, hgl, hq0]
      exact ⟨_, ⟨(S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).1, le_of_eq (S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).2.symm, rfl⟩, rfl⟩
    have hxA : α i x ∈ A₀ := Or.inl (mem_iUnion.mpr ⟨i, ⟨x, hxD, rfl⟩⟩)
    obtain ⟨z, _, hzW, hzEq, hΦz, hzvW, _, _⟩ := hHit _ hxA hyT
    rcases hyS with ⟨_, ⟨q, ⟨hq_s, hq0⟩, rfl⟩, hSEq⟩
    have hq0' : (q.2 : Euc2) = 0 := hq0
    have hq' : ‖(q.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hq_s
    let θ_s : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
        inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne'])⟩
    obtain ⟨a, _, hθ⟩ := step1_torus_principal_angle θ_s
    let u_s : Euc2 := WithLp.toLp 2 ![a, 0]
    have hsu_eq : step1_seamZero g l u_s = handleToEuc4 q := by
      simp only [step1_seamZero, handleToEuc4, u_s, Matrix.cons_val_zero]; congr 1
      refine Prod.ext ?_ hq0'.symm
      rw [hθ]; change punctureCenter g l + punctureRadius g • ((punctureRadius g)⁻¹ • (q.1.1 - punctureCenter g l)) = q.1.1
      rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
    have hus_mem : u_s ∈ U_seam := ⟨by change S_B.baseMap (step1_seamZero g l u_s) ∈ F_l '' W_l; rw [hsu_eq, hSEq, hΦz]; exact ⟨z + v, hzvW, rfl⟩,
      by change step1_seamZero g l u_s ∈ S_B.baseOpenDom; rw [hsu_eq]; exact S_B.base_subset_dom ⟨q, punctureSeam_subset_puncturedDiscBase S_B.genus_pos l hq_s, rfl⟩⟩
    have htr := hv_tr (eAf (Sum.inl i)) (eBf true) x (by
      simp only [U₁, Equiv.symm_apply_apply]; exact ⟨z, hzW, hzEq⟩) u_s (by simpa [U₂] using hus_mem)
    have htr' : IsTransverseAt (fun y => inv_l (α i y) + v)
        (inv_l ∘ (S_B.baseMap ∘ step1_seamZero g l)) x u_s := by simpa [f₁, f₂] using htr
    have hcd_s : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_l ∘ (S_B.baseMap ∘ step1_seamZero g l)) U_seam :=
      hinvl_cd.comp (S_B.contMDiffOn_baseMap.comp (step1_contDiff_seamZero g l).contMDiff.contMDiffOn fun _ hx => hx.2) fun _ hx => hx.1
    have hdiff_s : DifferentiableAt ℝ (inv_l ∘ (S_B.baseMap ∘ step1_seamZero g l)) u_s :=
      ((contMDiffOn_iff_contDiffOn.mp hcd_s).contDiffAt (hUseam_open.mem_nhds hus_mem)).differentiableAt (by simp)
    exact step1_transverse_seam_ne (fun t => by simp [step1_seamZero, u_s]) hdiff_s htr'
      (by
        change inv_l (α i x) + v = inv_l (S_B.baseMap (step1_seamZero g l u_s))
        rw [← hzEq, hleftl z hzW, hsu_eq, hSEq, hΦz, hleftl (z + v) hzvW])
  · -- Disjointness of `Φ '' P_dp` from `T_l`!
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyT
    obtain ⟨z, _, hzW, hzEq, _, _, hv0, huSq⟩ := hHit p (Or.inr hp) hyT
    have hp_in : p ∈ P_dp_in := ⟨hp, ⟨z, hzW, hzEq⟩⟩
    have htr := hv_tr (eAf (Sum.inr ⟨p, hp_in⟩)) (eBf false) 0 (by simp [U₁]) (euc4ToEuc2Prod (z + v)).1 (by simpa [U₂] using huSq)
    have htr' : IsTransverseAt (fun _ : Euc2 => inv_l p + v) (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) 0 (euc4ToEuc2Prod (z + v)).1 := by
      simpa [f₁, f₂] using htr
    exact step1_transverse_const_left_ne htr' (by rw [← hzEq, hleftl z hzW, ← hv0, euc2ProdToEuc4_euc4ToEuc2Prod])

theorem step1_push_family_to_transverse_base
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B)
    {N : ℕ} {b_C : Fin N → FramedDiskBoundary M K} (C : ∀ i : Fin N, SmoothCap4D (b_C i))
    (V Z_fix : Set M) (hV_open : IsOpen V) (hZ_closed : IsClosed Z_fix)
    (hCore_sub_V : S_B.toThickened.coreSurface ⊆ V)
    (hT_disj_Z : ∀ l, Disjoint (S_B.torusMap l '' modelPuncturedTorusCore) Z_fix)
    (hHits_disj_Z : Disjoint ((⋃ i : Fin N, Set.range (C i).disc.core) ∩ S_B.toThickened.coreSurface) Z_fix)
    (hbB_sub_Z : Set.range b_B.map ⊆ Z_fix)
    (P_dp : Set M) (hPdp_fin : P_dp.Finite)
    (hPdp_disj_Z : Disjoint (P_dp ∩ S_B.toThickened.coreSurface) Z_fix)
    (hDisj_basis : Disjoint ((⋃ i : Fin N, Set.range (C i).disc.core) ∪ P_dp) (step1_surfaceBasisCoreSet S_B))
    (P_avoid : Set (Euc 2)) (hPavoid_fin : P_avoid.Finite) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ V, Φ x = x) ∧
      (∀ x ∈ Z_fix, Φ x = x) ∧
      (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧
      MapsTo Φ V V ∧
      (∀ i : Fin N, ∀ l : Fin S_B.toThickened.genus,
        Disjoint (Φ '' Set.range (C i).disc.core) (S_B.torusMap l '' modelPuncturedTorusCore)) ∧
      (∀ i : Fin N, ∀ x : ClosedD2, Φ ((C i).disc.core x) ∈ S_B.toThickened.coreSurface →
        ∃ u ∈ strictRootPuncturedBase S_B.toThickened.genus,
          S_B.baseMap (euc2ProdToEuc4 (u, 0)) = Φ ((C i).disc.core x)) ∧
      (∀ i : Fin N, ∀ x : ClosedD2, ∀ u ∈ strictRootPuncturedBase S_B.toThickened.genus,
        IsManifoldTransverseAt 4 (Φ ∘ discCoreMap4D (C i).disc)
          (fun w : Euc2 => S_B.baseMap (euc2ProdToEuc4 (w, 0))) x.1 u) ∧
      (∀ i : Fin N, {p : ClosedD2 × Euc2 | p.2 ∈ strictRootPuncturedBase S_B.toThickened.genus ∧
        Φ ((C i).disc.core p.1) = S_B.baseMap (euc2ProdToEuc4 (p.2, 0))}.Finite) ∧
      (∀ i : Fin N, ∀ x : ClosedD2, ∀ u ∈ P_avoid,
        u ∈ strictRootPuncturedBase S_B.toThickened.genus →
        Φ ((C i).disc.core x) ≠ S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∧
      Disjoint (Φ '' P_dp) S_B.toThickened.coreSurface := by
  classical
  let g := S_B.toThickened.genus
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hT_sub_core (l : Fin g) : S_B.torusMap l '' modelPuncturedTorusCore ⊆ S_B.toThickened.coreSurface := by
    rw [S_B.coreSurface_eq]
    exact (subset_iUnion (fun j : Fin g => S_B.torusMap j '' modelPuncturedTorusCore) l).trans subset_union_right
  have hT_cpt (l : Fin g) : IsCompact (S_B.torusMap l '' modelPuncturedTorusCore) := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hCore_cpt : IsCompact modelPuncturedTorusCore := hcl.isCompact.image (by
      have hEq : (fun p : BoundaryS1 × BoundaryS1 => torusThickMap p.1.1 p.2.1 0) =
          fun p => euc2ProdToEuc4 (p.1.1, p.2.1) := by
        funext p; unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
      rw [hEq]
      exact contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
    exact hCore_cpt.image_of_continuousOn
      ((S_B.contMDiffOn_torusMap l).continuousOn.mono fun x hx => S_B.torus_subset_dom l (by
        rcases hx with ⟨p, hp, rfl⟩; exact ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩))
  -- Step 1: Iterate `step1_torus_single_transverse_relBasis` over `s : Finset (Fin g)` keeping `Z_fix`, `step1_surfaceBasisCoreSet S_B`, and all `T l'` (`l' ≠ l`) fixed!
  have hIter1 : ∀ s : Finset (Fin g), ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ V, Φ x = x) ∧ (∀ x ∈ Z_fix, Φ x = x) ∧
      (∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x) ∧ MapsTo Φ V V ∧
      (∀ l ∈ s, ((Φ '' (⋃ i : Fin N, Set.range (C i).disc.core)) ∩ (S_B.torusMap l '' modelPuncturedTorusCore)).Finite) ∧
      (∀ l ∈ s, Disjoint (Φ '' (⋃ i : Fin N, Set.range (C i).disc.core))
        (S_B.baseMap '' (handleToEuc4 '' (punctureSeam g l ∩ {q : StandardHandle | (q.2 : Euc2) = 0})))) ∧
      (∀ l ∈ s, Disjoint (Φ '' P_dp) (S_B.torusMap l '' modelPuncturedTorusCore)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h,
        by simp, by simp, by simp⟩
    | @insert l s hls ih =>
      obtain ⟨Φ, hΦ_out, hΦ_Z, hΦ_B, hΦ_V, hFin_s, hNS_s, hPdp_s⟩ := ih
      let Z_ex : Set M := ⋃ l' : {l' : Fin g // l' ≠ l}, S_B.torusMap l'.1 '' modelPuncturedTorusCore
      have hZex_cl : IsClosed Z_ex := isClosed_iUnion_of_finite fun l' => (hT_cpt l'.1).isClosed
      have hTl_Zex : Disjoint (S_B.torusMap l '' modelPuncturedTorusCore) Z_ex :=
        disjoint_iUnion_right.mpr fun l' => (S_B.torus_pw_disjoint l'.2.symm).mono
          (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, rfl⟩)
          (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, rfl⟩)
      have hCoreEq : (⋃ i : Fin N, (Φ ∘ discCoreMap4D (C i).disc) '' ClosedD2) =
          Φ '' (⋃ i : Fin N, Set.range (C i).disc.core) := by
        ext y; constructor
        · intro hy; rcases mem_iUnion.mp hy with ⟨i, x, hxD, rfl⟩
          refine ⟨(C i).disc.core ⟨x, hxD⟩, mem_iUnion.mpr ⟨i, ⟨⟨x, hxD⟩, rfl⟩⟩, ?_⟩
          change Φ ((C i).disc.core ⟨x, hxD⟩) = Φ (discCoreMap4D (C i).disc x)
          congr 1; exact ((C i).disc.extMap_eq (⟨x, hxD⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        · rintro ⟨_, hx, rfl⟩; rcases mem_iUnion.mp hx with ⟨i, ⟨x, rfl⟩⟩
          refine mem_iUnion.mpr ⟨i, x.1, x.2, ?_⟩
          change Φ (discCoreMap4D (C i).disc x.1) = Φ ((C i).disc.core x)
          congr 1; exact (C i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hDisj_bΦ : Disjoint ((⋃ i : Fin N, (Φ ∘ discCoreMap4D (C i).disc) '' ClosedD2) ∪ Φ '' P_dp)
          (step1_surfaceBasisCoreSet S_B) := by
        rw [hCoreEq, ← image_union, Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hb
        have hfix : Φ (Φ x) = Φ x := hΦ_B (Φ x) hb
        exact Set.disjoint_left.mp hDisj_basis hx (Φ.injective hfix ▸ hb)
      obtain ⟨Ψ, hΨ_out, hΨ_Z, hΨ_B, hΨ_Zex, hΨ_V, hΨ_fin, hΨ_ns, hΨ_pdp⟩ :=
        step1_torus_single_transverse_relBasis S_B l
          (fun i => Φ ∘ discCoreMap4D (C i).disc)
          (fun i => Φ.contMDiff_fwd.comp ((C i).disc.contMDiff_extMap.comp
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff))
          V Z_fix Z_ex hV_open hZ_closed hZex_cl ((hT_sub_core l).trans hCore_sub_V)
          (hT_disj_Z l) hTl_Zex (Φ '' P_dp) (hPdp_fin.image Φ) hDisj_bΦ
      rw [hCoreEq] at hΨ_fin hΨ_ns
      have hSeam_sub_T : ∀ l' : Fin g,
          S_B.baseMap '' (handleToEuc4 '' (punctureSeam g l' ∩ {q : StandardHandle | (q.2 : Euc2) = 0})) ⊆
            S_B.torusMap l' '' modelPuncturedTorusCore := fun l' => by
        rintro _ ⟨_, ⟨q, ⟨hq_s, hq0⟩, rfl⟩, rfl⟩
        have hq' : ‖(q.1 : Euc2) - punctureCenter g l'‖ = punctureRadius g := hq_s
        let θ_s : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l'), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
            inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne'])⟩
        let pa : attachingRegion := ⟨(boundaryS1ToD2 θ_s, q.2), θ_s.2⟩
        have hp_eq : punctureSeamMap g S_B.genus_pos l' pa = q := by
          refine Prod.ext (Subtype.ext ?_) rfl
          change punctureCenter g l' + punctureRadius g • ((punctureRadius g)⁻¹ • (q.1.1 - punctureCenter g l')) = q.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
        have hgl := S_B.seam_glue l' pa; rw [hp_eq] at hgl
        rw [hgl, hq0]
        exact ⟨_, ⟨(S_B.seamParam l' ⟨pa.1.1.1, pa.2⟩).1, le_of_eq (S_B.seamParam l' ⟨pa.1.1.1, pa.2⟩).2.symm, rfl⟩, rfl⟩
      refine ⟨Φ.trans Ψ,
        fun x hx => by change Ψ (Φ x) = x; rw [hΦ_out x hx, hΨ_out x hx],
        fun x hx => by change Ψ (Φ x) = x; rw [hΦ_Z x hx, hΨ_Z x hx],
        fun x hx => by change Ψ (Φ x) = x; rw [hΦ_B x hx, hΨ_B x hx],
        fun x hx => hΨ_V (hΦ_V hx), ?_, ?_, ?_⟩
      · intro l' hl'
        rcases Finset.mem_insert.mp hl' with rfl | hl's
        · change ((Ψ ∘ Φ) '' _ ∩ _).Finite; rw [image_comp]; exact hΨ_fin
        · have hne : l' ≠ l := fun h => hls (h ▸ hl's)
          have hEq : ((Ψ ∘ Φ) '' (⋃ i : Fin N, Set.range (C i).disc.core)) ∩ (S_B.torusMap l' '' modelPuncturedTorusCore) =
              (Φ '' (⋃ i : Fin N, Set.range (C i).disc.core)) ∩ (S_B.torusMap l' '' modelPuncturedTorusCore) := by
            rw [image_comp]; ext y; constructor
            · rintro ⟨⟨x, hx, rfl⟩, hyT⟩
              have hfix : Ψ (Ψ x) = Ψ x := hΨ_Zex (Ψ x) (mem_iUnion.mpr ⟨⟨l', hne⟩, hyT⟩)
              exact ⟨(Ψ.injective hfix.symm) ▸ hx, hyT⟩
            · rintro ⟨hyA, hyT⟩
              exact ⟨⟨y, hyA, hΨ_Zex y (mem_iUnion.mpr ⟨⟨l', hne⟩, hyT⟩)⟩, hyT⟩
          change ((Ψ ∘ Φ) '' _ ∩ _).Finite; rw [hEq]; exact hFin_s l' hl's
      · intro l' hl'
        rcases Finset.mem_insert.mp hl' with rfl | hl's
        · change Disjoint ((Ψ ∘ Φ) '' _) _; rw [image_comp]; exact hΨ_ns
        · have hne : l' ≠ l := fun h => hls (h ▸ hl's)
          rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyS
          have hfix : Ψ (Ψ (Φ x)) = Ψ (Φ x) := hΨ_Zex (Ψ (Φ x)) (mem_iUnion.mpr ⟨⟨l', hne⟩, hSeam_sub_T l' hyS⟩)
          have heq : Φ x = Ψ (Φ x) := Ψ.injective hfix.symm
          exact Set.disjoint_left.mp (hNS_s l' hl's) ⟨x, hx, heq⟩ hyS
      · intro l' hl'
        rcases Finset.mem_insert.mp hl' with rfl | hl's
        · change Disjoint ((Ψ ∘ Φ) '' P_dp) _; rw [image_comp]; exact hΨ_pdp
        · have hne : l' ≠ l := fun h => hls (h ▸ hl's)
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyT
          have hfix : Ψ (Ψ (Φ p)) = Ψ (Φ p) := hΨ_Zex (Ψ (Φ p)) (mem_iUnion.mpr ⟨⟨l', hne⟩, hyT⟩)
          have heq : Φ p = Ψ (Φ p) := Ψ.injective hfix.symm
          exact Set.disjoint_left.mp (hPdp_s l' hl's) ⟨p, hp, heq⟩ hyT
  obtain ⟨Φ₁, hΦ₁_Vout, hΦ₁_Zfix, hΦ₁_Bfix, hΦ₁_Vmap, hA₁_fin_u, hA₁_noSeam_u, hΦ₁_Pdp_disjT_u⟩ := hIter1 Finset.univ
  have hA₁_fin := fun l => hA₁_fin_u l (Finset.mem_univ l)
  have hA₁_noSeam := fun l => hA₁_noSeam_u l (Finset.mem_univ l)
  have hΦ₁_Pdp_disjT := fun l => hΦ₁_Pdp_disjT_u l (Finset.mem_univ l)
  let A₁ : Set M := Φ₁ '' (⋃ i : Fin N, Set.range (C i).disc.core)
  have hA₁_cl : IsClosed A₁ :=
    Φ₁.toHomeomorph.isClosedMap _ (isCompact_iUnion fun i => isCompact_range (C i).disc.core.continuous).isClosed
  have hA₁_disj_basis : Disjoint A₁ (step1_surfaceBasisCoreSet S_B) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hb
    have hfix : Φ₁ (Φ₁ x) = Φ₁ x := hΦ₁_Bfix (Φ₁ x) hb
    exact Set.disjoint_left.mp hDisj_basis (Or.inl hx) (Φ₁.injective hfix ▸ hb)
  -- Step 2: Push `A₁` completely off ALL `T_l` while keeping `Z_fix ∪ Φ₁ '' P_dp` and `step1_surfaceBasisCoreSet S_B` fixed pointwise!
  let Z₂ : Set M := Z_fix ∪ Φ₁ '' P_dp
  have hZ₂_cl : IsClosed Z₂ := hZ_closed.union (hPdp_fin.image Φ₁).isClosed
  obtain ⟨Φ₂, hΦ₂_out, hΦ₂_Z₂, hΦ₂_B, hΦ₂_V, hΦ₂_disjT⟩ :=
    step1_push_closed_off_all_torusCores S_B A₁ V Z₂ hA₁_cl hV_open hZ₂_cl
      (fun l => (hT_sub_core l).trans hCore_sub_V)
      (fun l => (hT_disj_Z l).union_right (hΦ₁_Pdp_disjT l).symm)
      hA₁_disj_basis hA₁_fin hA₁_noSeam
  let Φ₁₂ : SmoothDiffeo4D M := Φ₁.trans Φ₂
  have hΦ₁₂_out : ∀ x ∉ V, Φ₁₂ x = x := fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Vout x hx, hΦ₂_out x hx]
  have hΦ₁₂_Z : ∀ x ∈ Z_fix, Φ₁₂ x = x := fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Zfix x hx, hΦ₂_Z₂ x (Or.inl hx)]
  have hΦ₁₂_B : ∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ₁₂ x = x := fun x hx => by
    change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Bfix x hx, hΦ₂_B x hx]
  have hΦ₁₂_V : MapsTo Φ₁₂ V V := fun x hx => hΦ₂_V (hΦ₁_Vmap hx)
  have hΦ₁₂_disjT : ∀ l : Fin g, Disjoint (Φ₁₂ '' (⋃ i : Fin N, Set.range (C i).disc.core))
      (S_B.torusMap l '' modelPuncturedTorusCore) := fun l => by
    change Disjoint ((Φ₂ ∘ Φ₁) '' _) _; rw [image_comp]; exact hΦ₂_disjT l
  have hΦ₁₂_Pdp_disjT : ∀ l : Fin g, Disjoint (Φ₁₂ '' P_dp) (S_B.torusMap l '' modelPuncturedTorusCore) := fun l => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyT
    have hfix : Φ₂ (Φ₁ p) = Φ₁ p := hΦ₂_Z₂ (Φ₁ p) (Or.inr ⟨p, hp, rfl⟩)
    change Φ₂ (Φ₁ p) ∈ _ at hyT; rw [hfix] at hyT
    exact Set.disjoint_left.mp (hΦ₁_Pdp_disjT l) ⟨p, hp, rfl⟩ hyT
  -- Step 3: Flat-base bumped translation inside `S_B.baseMap '' (strictRootPuncturedBase g × OpenD2)`!
  let A₂ : Set M := (Φ₁₂ '' (⋃ i : Fin N, Set.range (C i).disc.core)) ∪ (Φ₁₂ '' P_dp)
  have hA₂_cpt : IsCompact A₂ :=
    ((isCompact_iUnion fun i => isCompact_range (C i).disc.core.continuous).image Φ₁₂.contMDiff_fwd.continuous).union
      (hPdp_fin.image Φ₁₂).isCompact
  have hA₂_disjT : ∀ l : Fin g, Disjoint A₂ (S_B.torusMap l '' modelPuncturedTorusCore) :=
    fun l => (hΦ₁₂_disjT l).union_left (hΦ₁₂_Pdp_disjT l)
  have hA₂_hits_noZ : Disjoint (A₂ ∩ S_B.toThickened.coreSurface) Z_fix := by
    rw [Set.disjoint_left]; rintro y ⟨hyA, hyC⟩ hyZ
    rcases hyA with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
    · have hxy : x = Φ₁₂ x := Φ₁₂.injective (hΦ₁₂_Z (Φ₁₂ x) hyZ).symm
      exact Set.disjoint_left.mp hHits_disj_Z ⟨hx, hxy.symm ▸ hyC⟩ (hxy.symm ▸ hyZ)
    · have hxy : p = Φ₁₂ p := Φ₁₂.injective (hΦ₁₂_Z (Φ₁₂ p) hyZ).symm
      exact Set.disjoint_left.mp hPdp_disj_Z ⟨hp, hxy.symm ▸ hyC⟩ (hxy.symm ▸ hyZ)
  -- Every point of `A₂ ∩ S_B.coreSurface` lies strictly in `S_B.baseMap '' (strictRootPuncturedBase g × {0})`!
  have hA₂_strict : ∀ y ∈ A₂ ∩ S_B.toThickened.coreSurface,
      ∃ u ∈ strictRootPuncturedBase g, S_B.baseMap (euc2ProdToEuc4 (u, 0)) = y := fun y ⟨hyA, hyC⟩ => by
    rw [S_B.coreSurface_eq] at hyC
    rcases hyC with ⟨_, ⟨q, ⟨hq_p, hq0⟩, rfl⟩, rfl⟩ | htor
    · have hq0' : (q.2 : Euc2) = 0 := hq0
      refine ⟨q.1.1, ⟨?_, fun l => ?_⟩, by simp only [handleToEuc4, hq0']⟩
      · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) fun h1 => ?_
        let pa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩
        exact Set.disjoint_left.mp hA₂_hits_noZ ⟨hyA, by rw [S_B.coreSurface_eq]; exact Or.inl ⟨_, ⟨q, ⟨hq_p, hq0⟩, rfl⟩, rfl⟩⟩
          (hbB_sub_Z ⟨pa, (S_B.agrees_b pa).symm⟩)
      · refine lt_of_le_of_ne (hq_p l) fun hEq => ?_
        have hq' : ‖(q.1 : Euc2) - punctureCenter g l‖ = punctureRadius g := hEq.symm
        let u : Euc2 := (punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l)
        have hu1 : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S_B.genus_pos), hq',
            inv_mul_cancel₀ (punctureRadius_pos S_B.genus_pos).ne']
        let pa : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hp_eq : punctureSeamMap g S_B.genus_pos l pa = q := by
          refine Prod.ext (Subtype.ext ?_) rfl
          change punctureCenter g l + punctureRadius g • u = q.1.1
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S_B.genus_pos).ne', one_smul, add_comm, sub_add_cancel]
        have hgl := S_B.seam_glue l pa; rw [hp_eq] at hgl
        exact Set.disjoint_left.mp (hA₂_disjT l) hyA (by
          rw [hgl, hq0]; exact ⟨_, ⟨(S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).1, le_of_eq (S_B.seamParam l ⟨pa.1.1.1, pa.2⟩).2.symm, rfl⟩, rfl⟩)
    · rcases mem_iUnion.mp htor with ⟨l, hl⟩
      exact absurd hl (Set.disjoint_left.mp (hA₂_disjT l) hyA)
  -- Build open flat embedding `W_flat ⊆ U_flat_euc` covering compact `K_hits_euc`!
  let U_strict : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ strictRootPuncturedBase g ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hUstrict_open : IsOpen U_strict := by
    have h1 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} := isOpen_lt euc4FstCLM.continuous.norm continuous_const
    have h2 : IsOpen {z : Euc4 | ∀ l : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g l‖} := by
      rw [show {z : Euc4 | ∀ l : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g l‖} =
          ⋂ l : Fin g, {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g l‖} by ext z; simp]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
    exact (h1.inter h2).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hUstrict_sub_base : U_strict ⊆ handleToEuc4 '' puncturedDiscBase g S_B.genus_pos := fun z hz =>
    ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩),
      fun l => (hz.1.2 l).le, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hUstrict_core_iff : ∀ z ∈ U_strict, S_B.baseMap z ∈ S_B.toThickened.coreSurface ↔ (euc4ToEuc2Prod z).2 = 0 := fun z hz => by
    constructor
    · intro hc; rw [S_B.coreSurface_eq] at hc
      rcases hc with ⟨w, ⟨q, ⟨hq_p, hq0⟩, rfl⟩, hEq⟩ | htor
      · have hzw := S_B.injOn_base (hUstrict_sub_base hz) ⟨q, hq_p, rfl⟩ hEq.symm
        have hq0' : (q.2 : Euc2) = 0 := hq0
        rw [hzw]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hq0']
      · rcases mem_iUnion.mp htor with ⟨l, _, ⟨p, hp, rfl⟩, hEq⟩
        have hmem_inter : S_B.baseMap z ∈ (S_B.baseMap '' (handleToEuc4 '' puncturedDiscBase g S_B.genus_pos)) ∩
            (S_B.torusMap l '' modelPuncturedTorus4D) :=
          ⟨⟨z, hUstrict_sub_base hz, rfl⟩, ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, hEq⟩⟩
        rw [S_B.base_inter_torus l] at hmem_inter
        rcases hmem_inter with ⟨_, ⟨q, hq_s, rfl⟩, hEq'⟩
        have hzq := S_B.injOn_base (hUstrict_sub_base hz) ⟨q, punctureSeam_subset_puncturedDiscBase S_B.genus_pos l hq_s, rfl⟩ hEq'.symm
        have hlt := hz.1.2 l; rw [hzq] at hlt
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hlt
        exact absurd hq_s (ne_of_gt hlt)
    · intro hv0; rw [S_B.coreSurface_eq]; left
      exact ⟨z, ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩), ⟨fun l => (hz.1.2 l).le, hv0⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩, rfl⟩
  let U_flat : Set Euc4 := U_strict ∩ S_B.baseMap ⁻¹' (V \ Z_fix)
  have hUflat_open : IsOpen U_flat :=
    ((S_B.contMDiffOn_baseMap.mono (hUstrict_sub_base.trans S_B.base_subset_dom)).continuousOn).isOpen_inter_preimage
      hUstrict_open (hV_open.sdiff hZ_closed)
  let K_hits : Set Euc4 := {z : Euc4 | z ∈ handleToEuc4 '' (puncturedDiscBase g S_B.genus_pos ∩
    {p : StandardHandle | (p.2 : Euc2) = 0}) ∧ S_B.baseMap z ∈ A₂}
  have hKhits_cpt : IsCompact K_hits := by
    have hD_cpt : IsCompact (handleToEuc4 '' (puncturedDiscBase g S_B.genus_pos ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) :=
      ((isCompact_puncturedDiscBase g S_B.genus_pos).inter_right
        (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image isEmbedding_handleToEuc4.continuous
    refine hD_cpt.of_isClosed_subset ?_ (fun _ h => h.1)
    exact (S_B.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S_B.base_subset_dom)).preimage_isClosed_of_isClosed
      hD_cpt.isClosed hA₂_cpt.isClosed
  have hKhits_sub : K_hits ⊆ U_flat := fun z ⟨hzD, hzA⟩ => by
    have hzC : S_B.baseMap z ∈ S_B.toThickened.coreSurface := by rw [S_B.coreSurface_eq]; exact Or.inl ⟨z, hzD, rfl⟩
    obtain ⟨u, hu, hEq⟩ := hA₂_strict (S_B.baseMap z) ⟨hzA, hzC⟩
    have hzu : z = euc2ProdToEuc4 (u, 0) :=
      S_B.injOn_base (image_mono inter_subset_left hzD)
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hu.2 l).le, rfl⟩ hEq.symm
    refine ⟨?_, hCore_sub_V hzC, Set.disjoint_left.mp hA₂_hits_noZ ⟨hzA, hzC⟩⟩
    rw [hzu]; exact ⟨by simpa using hu, by simp⟩
  obtain ⟨W_flat, inv_flat, hWflat_open, hKhits_Wflat, hWflat_Uflat, _, hFWflat_open, hinvf_cd, hleftf, hrightf⟩ :=
    exists_open_diffeo_of_compact_injOn hUflat_open hKhits_cpt hKhits_sub
      (S_B.contMDiffOn_baseMap.mono ((inter_subset_left.trans hUstrict_sub_base).trans S_B.base_subset_dom))
      (fun z hz => S_B.bij_fderiv_baseMap z (S_B.base_subset_dom (hUstrict_sub_base hz.1)))
      (S_B.injOn_base.mono (fun z hz => image_mono inter_subset_left hz.1))
  -- Cover compact `K_hits` by finitely many balls `Metric.ball c (r/6)` with `closedBall c r ⊆ W_flat`!
  have hCov : ∀ z : Euc4, ∃ r > 0, z ∈ K_hits → Metric.closedBall z r ⊆ W_flat := fun z => by
    by_cases hz : z ∈ K_hits
    · obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hWflat_open z (hKhits_Wflat hz)
      exact ⟨r / 2, half_pos hr0, fun _ => (Metric.closedBall_subset_ball (by linarith)).trans hr_sub⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hz⟩
  choose r_cov hr_cov_pos hr_cov_sub using hCov
  obtain ⟨s_fin, hs_mem, hs_cov⟩ := hKhits_cpt.elim_nhds_subcover (fun z : Euc4 => Metric.ball z (r_cov z / 6))
    (fun z _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (div_pos (hr_cov_pos z) (by norm_num))))
  let χ : Euc4 → ℝ := fun z => 1 - ∏ k ∈ s_fin, (1 - boxBump4D k (r_cov k) z)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hprod_cd : ∀ t : Finset Euc4, ContDiff ℝ ∞ (fun z => ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z)) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have heq : (fun z => ∏ k ∈ insert a s, (1 - boxBump4D k (r_cov k) z)) =
            fun z => (1 - boxBump4D a (r_cov a) z) * ∏ k ∈ s, (1 - boxBump4D k (r_cov k) z) :=
          funext fun z => Finset.prod_insert ha
        rw [heq]
        exact (contDiff_const.sub (contDiff_boxBump4D a (r_cov a))).mul ih
    exact contDiff_const.sub (hprod_cd s_fin)
  let K_g : Set Euc4 := ⋃ k ∈ s_fin, Metric.closedBall k (r_cov k)
  have hKg_cpt : IsCompact K_g := s_fin.isCompact_biUnion fun k _ => isCompact_closedBall _ _
  have hKg_sub : K_g ⊆ W_flat := iUnion₂_subset fun k hk => hr_cov_sub k (hs_mem k hk)
  have hχ_out : ∀ z, z ∉ K_g → χ z = 0 := fun z hz => by
    have hprod : ∏ k ∈ s_fin, (1 - boxBump4D k (r_cov k) z) = 1 :=
      Finset.prod_eq_one fun k hk => by
        rw [boxBump4D_eq_zero_of_not_mem_ball (hr_cov_pos k) fun hb =>
          hz (mem_biUnion hk (Metric.ball_subset_closedBall hb)), sub_zero]
    dsimp only [χ]; rw [hprod]; ring
  let B_core : Set Euc4 := ⋃ k ∈ s_fin, Metric.ball k (r_cov k / 6)
  have hBcore_open : IsOpen B_core := isOpen_biUnion fun k _ => Metric.isOpen_ball
  have hKhits_Bcore : K_hits ⊆ B_core := hs_cov
  have hχ_one_core : ∀ z ∈ B_core, χ z = 1 := fun z hz => by
    rcases mem_iUnion₂.mp hz with ⟨k, hk, hzk⟩
    have hbox : boxBump4D k (r_cov k) z = 1 := boxBump4D_eq_one_on_core (hr_cov_pos k) fun i => by
      have hdist : ‖z - k‖ < r_cov k / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hzk
      have hcoord : |z i - k i| ≤ ‖z - k‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - k) i
      linarith
    have hprod : ∏ j ∈ s_fin, (1 - boxBump4D j (r_cov j) z) = 0 :=
      Finset.prod_eq_zero hk (by rw [hbox, sub_self])
    dsimp only [χ]; rw [hprod]; ring
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have hfactor : ∀ k ∈ s_fin, 0 ≤ 1 - boxBump4D k (r_cov k) z ∧ 1 - boxBump4D k (r_cov k) z ≤ 1 := fun k _ => by
      have hb0 : 0 ≤ boxBump4D k (r_cov k) z := by
        unfold boxBump4D
        exact mul_nonneg (mul_nonneg (mul_nonneg (smoothBoxBump1D_bounds _ _ _).1 (smoothBoxBump1D_bounds _ _ _).1)
          (smoothBoxBump1D_bounds _ _ _).1) (smoothBoxBump1D_bounds _ _ _).1
      have hb1 : boxBump4D k (r_cov k) z ≤ 1 := by
        unfold boxBump4D
        have h0 := smoothBoxBump1D_bounds (k 0 - r_cov k / 2) (k 0 + r_cov k / 2) (z 0)
        have h1 := smoothBoxBump1D_bounds (k 1 - r_cov k / 2) (k 1 + r_cov k / 2) (z 1)
        have h2 := smoothBoxBump1D_bounds (k 2 - r_cov k / 2) (k 2 + r_cov k / 2) (z 2)
        have h3 := smoothBoxBump1D_bounds (k 3 - r_cov k / 2) (k 3 + r_cov k / 2) (z 3)
        have hm01 : smoothBoxBump1D (k 0 - r_cov k / 2) (k 0 + r_cov k / 2) (z 0) *
            smoothBoxBump1D (k 1 - r_cov k / 2) (k 1 + r_cov k / 2) (z 1) ≤ 1 := by nlinarith
        have hm23 : smoothBoxBump1D (k 2 - r_cov k / 2) (k 2 + r_cov k / 2) (z 2) *
            smoothBoxBump1D (k 3 - r_cov k / 2) (k 3 + r_cov k / 2) (z 3) ≤ 1 := by nlinarith
        nlinarith [mul_nonneg h0.1 h1.1, mul_nonneg h2.1 h3.1]
      exact ⟨by linarith, by linarith⟩
    have hp01 : ∀ t : Finset Euc4, (∀ k ∈ t, 0 ≤ 1 - boxBump4D k (r_cov k) z ∧ 1 - boxBump4D k (r_cov k) z ≤ 1) →
        0 ≤ ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z) ∧ ∏ k ∈ t, (1 - boxBump4D k (r_cov k) z) ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hf
        rw [Finset.prod_insert ha]
        have ha' := hf a (Finset.mem_insert_self a s)
        have hs' := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
        exact ⟨mul_nonneg ha'.1 hs'.1, by nlinarith⟩
    have ⟨hp0, hp1⟩ := hp01 s_fin hfactor
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  -- Positive clearance `r_clear > 0` of `A₂` from `{v = 0}` on the compact transition set `K_g \ B_core`!
  let K_trans : Set Euc4 := (K_g \ B_core) ∩ S_B.baseMap ⁻¹' A₂
  have hKtrans_cpt : IsCompact K_trans := by
    refine (hKg_cpt.diff hBcore_open).of_isClosed_subset ?_ (fun _ h => h.1)
    exact (S_B.contMDiffOn_baseMap.continuousOn.mono (((sdiff_subset.trans hKg_sub).trans hWflat_Uflat).trans
        ((inter_subset_left.trans hUstrict_sub_base).trans S_B.base_subset_dom))).preimage_isClosed_of_isClosed
      (hKg_cpt.diff hBcore_open).isClosed hA₂_cpt.isClosed
  have hKtrans_vne : ∀ z ∈ K_trans, 0 < ‖(euc4ToEuc2Prod z).2‖ := fun z ⟨⟨hzKg, hznotB⟩, hzA⟩ => by
    refine norm_pos_iff.mpr fun hv0 => hznotB (hKhits_Bcore ⟨?_, hzA⟩)
    have hzSt := (hWflat_Uflat (hKg_sub hzKg)).1
    exact ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzSt.1.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzSt.2.le⟩),
      ⟨fun l => (hzSt.1.2 l).le, hv0⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hr_clear_ex : ∃ r_clear > 0, ∀ z ∈ K_trans, r_clear ≤ ‖(euc4ToEuc2Prod z).2‖ := by
    by_cases hE : K_trans = ∅
    · exact ⟨1, zero_lt_one, fun z hz => absurd (hE ▸ hz) (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hKtrans_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hE)
        euc4SndCLM.continuous.norm.continuousOn
      exact ⟨‖(euc4ToEuc2Prod z₀).2‖, hKtrans_vne z₀ hz₀, fun z hz => hmin hz⟩
  obtain ⟨r_clear, hrclear_pos, hrclear_le⟩ := hr_clear_ex
  obtain ⟨δ_v, hδv_pos, hδv_diffeo⟩ := step1_bump_shift_is_diffeo hχ_cd hKg_cpt hχ_out
  let ε_v : ℝ := min δ_v (r_clear / 2)
  have hεv_pos : 0 < ε_v := lt_min hδv_pos (half_pos hrclear_pos)
  -- Apply `exists_small_translation_transverse_fin` in `Euc4`!
  let P_dp_in : Set M := {p ∈ P_dp | Φ₁₂ p ∈ S_B.baseMap '' W_flat}
  have hPdpin_fin : P_dp_in.Finite := hPdp_fin.subset (by exact fun _ h => h.1)
  let _ : Fintype P_dp_in := hPdpin_fin.fintype
  let _ : Fintype P_avoid := hPavoid_fin.fintype
  let A_f := Fin N ⊕ P_dp_in
  let B_f := Unit ⊕ P_avoid
  let eAf := Fintype.equivFin A_f
  let eBf := Fintype.equivFin B_f
  let U₁ : Fin (Fintype.card A_f) → Set Euc2 := fun idx =>
    match eAf.symm idx with
    | Sum.inl i => (Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' W_flat)
    | Sum.inr _ => Set.univ
  let f₁ : Fin (Fintype.card A_f) → Euc2 → Euc4 := fun idx =>
    match eAf.symm idx with
    | Sum.inl i => inv_flat ∘ (Φ₁₂ ∘ discCoreMap4D (C i).disc)
    | Sum.inr p => fun _ => inv_flat (Φ₁₂ p.1)
  let U₂ : Fin (Fintype.card B_f) → Set Euc2 := fun idx =>
    match eBf.symm idx with
    | Sum.inl _ => strictRootPuncturedBase g
    | Sum.inr _ => Set.univ
  let f₂ : Fin (Fintype.card B_f) → Euc2 → Euc4 := fun idx =>
    match eBf.symm idx with
    | Sum.inl _ => fun u => euc2ProdToEuc4 (u, 0)
    | Sum.inr u => fun _ => euc2ProdToEuc4 (u.1, 0)
  have hStrict_open : IsOpen (strictRootPuncturedBase g) := by
    have h1 : IsOpen {u : Euc2 | ‖u‖ < 1} := isOpen_lt continuous_norm continuous_const
    have h2 : IsOpen {u : Euc2 | ∀ l : Fin g, punctureRadius g < ‖u - punctureCenter g l‖} := by
      rw [show {u : Euc2 | ∀ l : Fin g, punctureRadius g < ‖u - punctureCenter g l‖} =
          ⋂ l : Fin g, {u : Euc2 | punctureRadius g < ‖u - punctureCenter g l‖} by ext u; simp]
      exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    exact h1.inter h2
  obtain ⟨v, hv_lt, hv_tr⟩ := exists_small_translation_transverse_fin (by omega : 2 + 2 = 4)
    (U₁ := U₁) (U₂ := U₂) (f₁ := f₁) (f₂ := f₂)
    (fun idx => by
      dsimp [U₁]; cases h : eAf.symm idx with
      | inl i =>
        exact hFWflat_open.preimage (Φ₁₂.contMDiff_fwd.continuous.comp ((C i).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))))
      | inr _ => exact isOpen_univ)
    (fun idx => by dsimp [U₂]; cases eBf.symm idx <;> [exact hStrict_open; exact isOpen_univ])
    (fun idx => by
      dsimp [U₁, f₁]; cases h : eAf.symm idx with
      | inl i =>
        have hcd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
            (inv_flat ∘ (Φ₁₂ ∘ discCoreMap4D (C i).disc))
            ((Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' W_flat)) :=
          hinvf_cd.comp (Φ₁₂.contMDiff_fwd.comp ((C i).disc.contMDiff_extMap.comp
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff)).contMDiffOn (fun _ hx => hx)
        exact (contMDiffOn_iff_contDiffOn.mp hcd).differentiableOn (by simp)
      | inr _ => exact differentiableOn_const _)
    (fun idx => by
      dsimp [U₂, f₂]; cases eBf.symm idx
      · exact fun u _ => (euc2ProdToEuc4CLM.differentiableAt.comp u
          (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc2)))).differentiableWithinAt
      · exact differentiableOn_const _)
    hεv_pos
  obtain ⟨g_inv, hginv_cd, hgl, hgr⟩ := hδv_diffeo v (hv_lt.trans_le (min_le_left _ _))
  let Φ₃_sub := SmoothDiffeo4D.ofOpenEmb hWflat_open hKg_cpt hKg_sub hFWflat_open
    (S_B.contMDiffOn_baseMap.mono ((hWflat_Uflat.trans (inter_subset_left.trans hUstrict_sub_base)).trans S_B.base_subset_dom))
    hinvf_cd hleftf hrightf (fun z => z + χ z • v) g_inv
    (contDiff_id.add (hχ_cd.smul contDiff_const)) hginv_cd hgl hgr
    (fun z hz => by rw [hχ_out z hz, zero_smul, add_zero])
  let Φ₃ : SmoothDiffeo4D M := Φ₃_sub.1
  let Φ : SmoothDiffeo4D M := Φ₁₂.trans Φ₃
  have hFKg_sub_VZ : S_B.baseMap '' K_g ⊆ V \ Z_fix := by
    rintro _ ⟨z, hz, rfl⟩; exact (hWflat_Uflat (hKg_sub hz)).2
  have hΦ₃_out : ∀ x ∉ S_B.baseMap '' K_g, Φ₃ x = x := Φ₃_sub.2.2.2
  have hΦ_Vout : ∀ x ∉ V, Φ x = x := fun x hx => by
    change Φ₃ (Φ₁₂ x) = x; rw [hΦ₁₂_out x hx, hΦ₃_out x fun h => hx (hFKg_sub_VZ h).1]
  have hΦ_Z : ∀ x ∈ Z_fix, Φ x = x := fun x hx => by
    change Φ₃ (Φ₁₂ x) = x; rw [hΦ₁₂_Z x hx, hΦ₃_out x fun h => (hFKg_sub_VZ h).2 hx]
  have hΦ_B : ∀ x ∈ step1_surfaceBasisCoreSet S_B, Φ x = x := fun x hx => by
    change Φ₃ (Φ₁₂ x) = x; rw [hΦ₁₂_B x hx]
    apply hΦ₃_out x
    rintro ⟨z, hzKg, hEq⟩
    have hzSt := (hWflat_Uflat (hKg_sub hzKg)).1
    rcases mem_iUnion.mp hx with ⟨l, hl⟩
    rcases mem_iUnion.mp hl with ⟨side, ⟨r, hrEq⟩⟩
    have hmem_inter : S_B.baseMap z ∈ (S_B.baseMap '' (handleToEuc4 '' puncturedDiscBase g S_B.genus_pos)) ∩
        (S_B.torusMap l '' modelPuncturedTorus4D) :=
      ⟨⟨z, hUstrict_sub_base hzSt, rfl⟩, ⟨_, basisCoreModelPoint_mem side r, hrEq.trans hEq.symm⟩⟩
    rw [S_B.base_inter_torus l] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨q, hq_s, rfl⟩, hEq'⟩
    have hzq := S_B.injOn_base (hUstrict_sub_base hzSt)
      ⟨q, punctureSeam_subset_puncturedDiscBase S_B.genus_pos l hq_s, rfl⟩ hEq'.symm
    have hlt := hzSt.1.2 l; rw [hzq] at hlt
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hlt
    exact absurd hq_s (ne_of_gt hlt)
  have hΦ_V : MapsTo Φ V V := fun x hx => by
    by_contra hnot; have he := Φ.injective (hΦ_Vout (Φ x) hnot); exact hnot (he.symm ▸ hx)
  -- Key characterization of ANY point `x ∈ A₂` whose image `Φ₃ x` hits `S_B.coreSurface`:
  have hHit_in_Bcore : ∀ x ∈ A₂, Φ₃ x ∈ S_B.toThickened.coreSurface →
      ∃ z ∈ B_core, z ∈ W_flat ∧ S_B.baseMap z = x ∧ Φ₃ x = S_B.baseMap (z + v) ∧ (euc4ToEuc2Prod (z + v)).2 = 0 ∧
        (euc4ToEuc2Prod (z + v)).1 ∈ strictRootPuncturedBase g := fun x hxA hyC => by
    by_cases hxK : x ∈ S_B.baseMap '' K_g
    · rcases hxK with ⟨z, hzKg, rfl⟩
      have hzW : z ∈ W_flat := hKg_sub hzKg
      have hΦ₃z : Φ₃ (S_B.baseMap z) = S_B.baseMap (z + χ z • v) := Φ₃_sub.2.1 z hzW
      have hz_img_W : z + χ z • v ∈ W_flat := by
        by_contra hnot
        have hnotK : z + χ z • v ∉ K_g := fun h => hnot (hKg_sub h)
        have h1 : (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v := by rw [hχ_out _ hnotK, zero_smul, add_zero]
        have h2 := congrArg g_inv h1
        rw [hgl, hgl] at h2
        -- Wait: `g (z + χ z • v) = z + χ z • v` and `g z = z + χ z • v` so `z + χ z • v = z ∈ W_flat`!
        have h3 : z + χ z • v = z := by
          have := congrArg g_inv (h1.trans rfl)
          rw [hgl] at this
          have h4 := congrArg g_inv (show (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v from h1)
          rw [hgl] at h4
          -- `g_inv (z + χ z • v) = z` by `hgl z`!
          rw [hgl] at h4; exact h4
        exact hnot (h3.symm ▸ hzW)
      rw [hΦ₃z] at hyC
      have hv0 : (euc4ToEuc2Prod (z + χ z • v)).2 = 0 := (hUstrict_core_iff _ (hWflat_Uflat hz_img_W).1).mp hyC
      have hzB : z ∈ B_core := by
        by_contra hznotB
        have hrc : r_clear ≤ ‖(euc4ToEuc2Prod z).2‖ := hrclear_le z ⟨⟨hzKg, hznotB⟩, hxA⟩
        have hdiff : ‖(euc4ToEuc2Prod z).2‖ = ‖(euc4ToEuc2Prod (χ z • v)).2‖ := by
          have hsum : (euc4ToEuc2Prod z).2 + (euc4ToEuc2Prod (χ z • v)).2 = 0 := by
            have h0 : euc4SndCLM (z + χ z • v) = 0 := hv0
            rwa [map_add] at h0
          have hneg : (euc4ToEuc2Prod z).2 = -(euc4ToEuc2Prod (χ z • v)).2 := eq_neg_of_add_eq_zero_left hsum
          rw [hneg, norm_neg]
        have hbd : ‖(euc4ToEuc2Prod (χ z • v)).2‖ ≤ ‖v‖ := by
          calc ‖(euc4ToEuc2Prod (χ z • v)).2‖ ≤ ‖χ z • v‖ := by
                have hsq2 : ‖(euc4ToEuc2Prod (χ z • v)).2‖ ^ 2 ≤ ‖χ z • v‖ ^ 2 := by
                  rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
                  simp only [euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
                  nlinarith [sq_nonneg ((χ z • v) 0), sq_nonneg ((χ z • v) 1)]
                nlinarith [norm_nonneg (χ z • v), norm_nonneg (euc4ToEuc2Prod (χ z • v)).2]
            _ = |χ z| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [(hχ_bounds z).1], (hχ_bounds z).2⟩) (norm_nonneg v)
            _ = ‖v‖ := one_mul _
        have hv_rc : ‖v‖ < r_clear / 2 := hv_lt.trans_le (min_le_right _ _)
        linarith
      have hχ1 : χ z = 1 := hχ_one_core z hzB
      rw [hχ1, one_smul] at hΦ₃z hz_img_W hv0
      exact ⟨z, hzB, hzW, rfl, hΦ₃z, hv0, (hWflat_Uflat hz_img_W).1.1⟩
    · rw [hΦ₃_out x hxK] at hyC
      obtain ⟨u, hu, hEq⟩ := hA₂_strict x ⟨hxA, hyC⟩
      have hmemKh : euc2ProdToEuc4 (u, 0) ∈ K_hits :=
        ⟨⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (hu.2 l).le, rfl⟩, rfl⟩,
          hEq.symm ▸ hxA⟩
      have hmemKg : euc2ProdToEuc4 (u, 0) ∈ K_g := by
        rcases mem_iUnion₂.mp (hKhits_Bcore hmemKh) with ⟨k, hk, hzk⟩
        exact mem_biUnion hk (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr_cov_pos k]) hzk))
      exact absurd ⟨_, hmemKg, hEq⟩ hxK
  -- Now discharge all 6 conclusions cleanly!
  have hΦ_disjT : ∀ i : Fin N, ∀ l : Fin g,
      Disjoint (Φ '' Set.range (C i).disc.core) (S_B.torusMap l '' modelPuncturedTorusCore) := fun i l => by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ hyT
    have hyC : Φ ((C i).disc.core x) ∈ S_B.toThickened.coreSurface := hT_sub_core l hyT
    have hxA : Φ₁₂ ((C i).disc.core x) ∈ A₂ := Or.inl ⟨_, mem_iUnion.mpr ⟨i, ⟨x, rfl⟩⟩, rfl⟩
    obtain ⟨z, _, _, _, hΦ₃z, hv0, hust⟩ := hHit_in_Bcore _ hxA hyC
    change Φ₃ (Φ₁₂ ((C i).disc.core x)) ∈ S_B.torusMap l '' modelPuncturedTorusCore at hyT
    rw [hΦ₃z] at hyT
    rcases hyT with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    have hzv_mem : z + v ∈ handleToEuc4 '' puncturedDiscBase g S_B.genus_pos :=
      ⟨(⟨(euc4ToEuc2Prod (z + v)).1, mem_closedBall_zero_iff.mpr hust.1.le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), fun l' => (hust.2 l').le, by
        dsimp [handleToEuc4]; rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
    have hmem_inter : S_B.baseMap (z + v) ∈ (S_B.baseMap '' (handleToEuc4 '' puncturedDiscBase g S_B.genus_pos)) ∩
        (S_B.torusMap l '' modelPuncturedTorus4D) :=
      ⟨⟨z + v, hzv_mem, rfl⟩,
        ⟨_, ⟨(p, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hp, trivial⟩, rfl⟩, hEq⟩⟩
    rw [S_B.base_inter_torus l] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨q, hq_s, rfl⟩, hEq'⟩
    have hzq := S_B.injOn_base hzv_mem
      ⟨q, punctureSeam_subset_puncturedDiscBase S_B.genus_pos l hq_s, rfl⟩ hEq'.symm
    have hlt := hust.2 l; rw [hzq] at hlt; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hlt
    exact absurd hq_s (ne_of_gt hlt)
  have hΦ_strict : ∀ i : Fin N, ∀ x : ClosedD2, Φ ((C i).disc.core x) ∈ S_B.toThickened.coreSurface →
      ∃ u ∈ strictRootPuncturedBase g, S_B.baseMap (euc2ProdToEuc4 (u, 0)) = Φ ((C i).disc.core x) := fun i x hyC => by
    have hxA : Φ₁₂ ((C i).disc.core x) ∈ A₂ := Or.inl ⟨_, mem_iUnion.mpr ⟨i, ⟨x, rfl⟩⟩, rfl⟩
    obtain ⟨z, _, _, _, hΦ₃z, hv0, hust⟩ := hHit_in_Bcore _ hxA hyC
    exact ⟨(euc4ToEuc2Prod (z + v)).1, hust, by
      change S_B.baseMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (z + v)).1, 0)) = Φ₃ (Φ₁₂ ((C i).disc.core x))
      rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod, hΦ₃z]⟩
  -- Chart-invariance helper for `S_B.baseMap` on `W_flat`:
  have hBase_tr : ∀ (i : Fin N) (x : ClosedD2) (u : Euc2), u ∈ strictRootPuncturedBase g →
      IsManifoldTransverseAt 4 (Φ ∘ discCoreMap4D (C i).disc)
        (fun w : Euc2 => S_B.baseMap (euc2ProdToEuc4 (w, 0))) x.1 u := fun i x u hu hEq => by
    have hcore : discCoreMap4D (C i).disc x.1 = (C i).disc.core x := (C i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hyC : Φ ((C i).disc.core x) ∈ S_B.toThickened.coreSurface := by
      rw [← hcore]; change (Φ ∘ discCoreMap4D (C i).disc) x.1 ∈ _; rw [hEq, S_B.coreSurface_eq]
      exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (hu.2 l).le, rfl⟩, rfl⟩, rfl⟩
    have hxA : Φ₁₂ ((C i).disc.core x) ∈ A₂ := Or.inl ⟨_, mem_iUnion.mpr ⟨i, ⟨x, rfl⟩⟩, rfl⟩
    obtain ⟨z, hzB, hzW, hzEq, hΦ₃z, hv0, hust⟩ := hHit_in_Bcore _ hxA hyC
    have hz_u : z + v = euc2ProdToEuc4 (u, 0) := by
      apply S_B.injOn_base
      · exact ⟨(⟨(euc4ToEuc2Prod (z + v)).1, mem_closedBall_zero_iff.mpr hust.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hust.2 l).le, by
          dsimp [handleToEuc4]; rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
      · exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hu.2 l).le, rfl⟩
      · rw [← hΦ₃z, ← hcore]; exact hEq
    have htr_euc := hv_tr (eAf (Sum.inl i)) (eBf (Sum.inl ())) x.1 (by
      simp only [U₁, Equiv.symm_apply_apply]; exact ⟨z, hzW, by rw [hzEq]; exact congrArg Φ₁₂ hcore.symm⟩) u (by simpa [U₂] using hu)
    have htr_euc' : IsTransverseAt (fun y : Euc2 => inv_flat (Φ₁₂ (discCoreMap4D (C i).disc y)) + v)
        (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) x.1 u := by simpa [f₁, f₂] using htr_euc
    have hEq_euc : inv_flat (Φ₁₂ (discCoreMap4D (C i).disc x.1)) + v = euc2ProdToEuc4 (u, 0) := by
      rw [hcore, ← hzEq, hleftf z hzW, hz_u]
    have htop_euc := htr_euc' hEq_euc
    -- Push `htop_euc` forward through the local diffeomorphism `ch ∘ S_B.baseMap` at `z + v = euc2ProdToEuc4 (u, 0)`!
    let ch := chartAt Euc4 ((Φ ∘ discCoreMap4D (C i).disc) x.1)
    have hzv_dom : euc2ProdToEuc4 (u, 0) ∈ S_B.baseOpenDom :=
      S_B.base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hu.2 l).le, rfl⟩
    have hzv_eq_ch : S_B.baseMap (euc2ProdToEuc4 (u, 0)) = (Φ ∘ discCoreMap4D (C i).disc) x.1 := hEq.symm
    have hS_cd : ContDiffAt ℝ ∞ (ch ∘ S_B.baseMap) (euc2ProdToEuc4 (u, 0)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := (Φ ∘ discCoreMap4D (C i).disc) x.1)).contMDiffAt
          (ch.open_source.mem_nhds (hzv_eq_ch.symm ▸ mem_chart_source Euc4 _))).comp _
            (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hzv_dom)))
    have hS_bij : Function.Bijective (fderiv ℝ (ch ∘ S_B.baseMap) (euc2ProdToEuc4 (u, 0))) := by
      simpa [ch, hzv_eq_ch] using S_B.bij_fderiv_baseMap (euc2ProdToEuc4 (u, 0)) hzv_dom
    have hev_a : (ch ∘ (Φ ∘ discCoreMap4D (C i).disc)) =ᶠ[𝓝 x.1]
        (ch ∘ S_B.baseMap) ∘ (fun y : Euc2 => inv_flat (Φ₁₂ (discCoreMap4D (C i).disc y)) + v) := by
      have hopen_pre : IsOpen ((Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' (W_flat ∩ B_core))) := by
        have hWBo : IsOpen (S_B.baseMap '' (W_flat ∩ B_core)) := by
          have : S_B.baseMap '' (W_flat ∩ B_core) = (S_B.baseMap '' W_flat) ∩ inv_flat ⁻¹' B_core := by
            ext y; constructor
            · rintro ⟨w, ⟨hwW, hwB⟩, rfl⟩; refine ⟨⟨w, hwW, rfl⟩, ?_⟩
              change inv_flat (S_B.baseMap w) ∈ B_core; rwa [hleftf w hwW]
            · rintro ⟨⟨w, hwW, rfl⟩, hwB⟩
              change inv_flat (S_B.baseMap w) ∈ B_core at hwB
              rw [hleftf w hwW] at hwB; exact ⟨w, ⟨hwW, hwB⟩, rfl⟩
          rw [this]; exact hinvf_cd.continuousOn.isOpen_inter_preimage hFWflat_open hBcore_open
        exact hWBo.preimage (Φ₁₂.contMDiff_fwd.continuous.comp ((C i).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))))
      have hx_mem : x.1 ∈ (Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' (W_flat ∩ B_core)) :=
        ⟨z, ⟨hzW, hzB⟩, by rw [hzEq]; exact congrArg Φ₁₂ hcore.symm⟩
      filter_upwards [hopen_pre.mem_nhds hx_mem] with y hy
      rcases hy with ⟨w, ⟨hwW, hwB⟩, hwEq⟩
      change ch (Φ₃ ((Φ₁₂ ∘ discCoreMap4D (C i).disc) y)) = ch (S_B.baseMap (inv_flat ((Φ₁₂ ∘ discCoreMap4D (C i).disc) y) + v))
      rw [← hwEq, hleftf w hwW, Φ₃_sub.2.1 w hwW, hχ_one_core w hwB, one_smul]
    have ha_diff : DifferentiableAt ℝ (fun y : Euc2 => inv_flat (Φ₁₂ (discCoreMap4D (C i).disc y)) + v) x.1 := by
      have hcd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_flat ∘ (Φ₁₂ ∘ discCoreMap4D (C i).disc))
          ((Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' W_flat)) :=
        hinvf_cd.comp (Φ₁₂.contMDiff_fwd.comp ((C i).disc.contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff)).contMDiffOn (fun _ hx => hx)
      have ho : IsOpen ((Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' W_flat)) :=
        hFWflat_open.preimage (Φ₁₂.contMDiff_fwd.continuous.comp ((C i).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))))
      have hx_in : x.1 ∈ (Φ₁₂ ∘ discCoreMap4D (C i).disc) ⁻¹' (S_B.baseMap '' W_flat) :=
        ⟨z, hzW, by rw [hzEq]; exact congrArg Φ₁₂ hcore.symm⟩
      exact (((contMDiffOn_iff_contDiffOn.mp hcd).contDiffAt (ho.mem_nhds hx_in)).differentiableAt (by simp)).add_const v
    have hb_diff : DifferentiableAt ℝ (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) u :=
      euc2ProdToEuc4CLM.differentiableAt.comp u (differentiableAt_id.prodMk (differentiableAt_const (0 : Euc2)))
    have hfd_a : fderiv ℝ (ch ∘ (Φ ∘ discCoreMap4D (C i).disc)) x.1 =
        (fderiv ℝ (ch ∘ S_B.baseMap) (euc2ProdToEuc4 (u, 0))).comp
          (fderiv ℝ (fun y : Euc2 => inv_flat (Φ₁₂ (discCoreMap4D (C i).disc y)) + v) x.1) := by
      rw [hev_a.fderiv_eq, fderiv_comp x.1 (by rw [hEq_euc]; exact hS_cd.differentiableAt (by simp)) ha_diff, hEq_euc]
    have hfd_b : fderiv ℝ (ch ∘ fun w : Euc2 => S_B.baseMap (euc2ProdToEuc4 (w, 0))) u =
        (fderiv ℝ (ch ∘ S_B.baseMap) (euc2ProdToEuc4 (u, 0))).comp
          (fderiv ℝ (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) u) :=
      fderiv_comp u (hS_cd.differentiableAt (by simp)) hb_diff
    change LinearMap.range (fderiv ℝ (ch ∘ (Φ ∘ discCoreMap4D (C i).disc)) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (ch ∘ fun w : Euc2 => S_B.baseMap (euc2ProdToEuc4 (w, 0))) u).toLinearMap = ⊤
    rw [hfd_a, hfd_b]
    change LinearMap.range ((fderiv ℝ (ch ∘ S_B.baseMap) (euc2ProdToEuc4 (u, 0))).toLinearMap.comp
        (fderiv ℝ (fun y : Euc2 => inv_flat (Φ₁₂ (discCoreMap4D (C i).disc y)) + v) x.1).toLinearMap) ⊔
      LinearMap.range ((fderiv ℝ (ch ∘ S_B.baseMap) (euc2ProdToEuc4 (u, 0))).toLinearMap.comp
        (fderiv ℝ (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) u).toLinearMap) = ⊤
    rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup, htop_euc, Submodule.map_top,
      LinearMap.range_eq_top.mpr hS_bij.2]
  refine ⟨Φ, hΦ_Vout, hΦ_Z, hΦ_B, hΦ_V, hΦ_disjT, hΦ_strict, hBase_tr, ?_, ?_, ?_⟩
  · intro i
    let K_u_sub : Set Euc2 := euc4FstCLM '' (K_g ∪ (fun z => z + v) '' K_g)
    have hKu_cpt : IsCompact K_u_sub :=
      (hKg_cpt.union (hKg_cpt.image (continuous_id.add continuous_const))).image euc4FstCLM.continuous
    -- Actually every hit `(x, u)` has `z ∈ B_core ⊆ K_g` and `u = (z + v).1`, AND `z + v ∈ W_flat ⊆ U_flat` so `u ∈ strictRootPuncturedBase g`!
    -- Even better: `K_u2 := euc4FstCLM '' ((fun z => z + χ z • v) '' K_g)` is compact and `⊆ strictRootPuncturedBase g`!
    let K_u2 : Set Euc2 := euc4FstCLM '' ((fun z => z + χ z • v) '' K_g)
    have hKu2_cpt : IsCompact K_u2 :=
      (hKg_cpt.image (continuous_id.add (hχ_cd.continuous.smul continuous_const))).image euc4FstCLM.continuous
    have hKu2_sub : K_u2 ⊆ strictRootPuncturedBase g := by
      rintro _ ⟨_, ⟨z, hzKg, rfl⟩, rfl⟩
      have hz_img_W : z + χ z • v ∈ W_flat := by
        by_contra hnot
        have hnotK : z + χ z • v ∉ K_g := fun h => hnot (hKg_sub h)
        have h1 : (z + χ z • v) + χ (z + χ z • v) • v = z + χ z • v := by rw [hχ_out _ hnotK, zero_smul, add_zero]
        have h4 := congrArg g_inv h1; rw [hgl, hgl] at h4
        exact hnot (h4.symm ▸ hKg_sub hzKg)
      exact (hWflat_Uflat hz_img_W).1.1
    have hFin_euc := finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
      (isCompact_closedBall (0 : Euc2) 1) isOpen_univ (subset_univ _)
      (Φ.contMDiff_fwd.comp_contMDiffOn ((C i).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
      hKu2_cpt hStrict_open hKu2_sub
      (S_B.contMDiffOn_baseMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
        fun u hu => S_B.base_subset_dom ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hu.2 l).le, rfl⟩)
      (fun x hx u hu => hBase_tr i ⟨x, hx⟩ u (hKu2_sub hu))
    have hinj_sub : Set.InjOn (fun p : ClosedD2 × Euc2 => (p.1.1, p.2))
        {p : ClosedD2 × Euc2 | p.2 ∈ strictRootPuncturedBase g ∧ Φ ((C i).disc.core p.1) = S_B.baseMap (euc2ProdToEuc4 (p.2, 0))} := by
      intro p₁ _ p₂ _ h
      dsimp only at h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
    refine Set.Finite.of_finite_image (hFin_euc.subset ?_) hinj_sub
    rintro _ ⟨⟨x, u⟩, ⟨hu, hEq⟩, rfl⟩
    have hyC : Φ ((C i).disc.core x) ∈ S_B.toThickened.coreSurface := by
      rw [hEq, S_B.coreSurface_eq]
      exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (hu.2 l).le, rfl⟩, rfl⟩, rfl⟩
    have hxA : Φ₁₂ ((C i).disc.core x) ∈ A₂ := Or.inl ⟨_, mem_iUnion.mpr ⟨i, ⟨x, rfl⟩⟩, rfl⟩
    obtain ⟨z, hzB, _, _, hΦ₃z, hv0, hust⟩ := hHit_in_Bcore _ hxA hyC
    have hzKg : z ∈ K_g := by
      rcases mem_iUnion₂.mp hzB with ⟨k, hk, hzk⟩
      exact mem_biUnion hk (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hr_cov_pos k]) hzk))
    have hzu : z + v = euc2ProdToEuc4 (u, 0) :=
      S_B.injOn_base
        ⟨(⟨(euc4ToEuc2Prod (z + v)).1, mem_closedBall_zero_iff.mpr hust.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          fun l => (hust.2 l).le, by dsimp [handleToEuc4]; rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hu.2 l).le, rfl⟩
        (hΦ₃z.symm.trans hEq)
    refine ⟨x.2, ?_, ?_⟩
    · refine ⟨z + χ z • v, ⟨z, hzKg, rfl⟩, ?_⟩
      rw [hχ_one_core z hzB, one_smul, hzu]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · have hcore : discCoreMap4D (C i).disc x.1 = (C i).disc.core x :=
        (C i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      change Φ (discCoreMap4D (C i).disc x.1) = S_B.baseMap (euc2ProdToEuc4 (u, 0))
      rw [hcore]; exact hEq
  · intro i x u huP huSt hEq
    have hyC : Φ ((C i).disc.core x) ∈ S_B.toThickened.coreSurface := by
      rw [hEq, S_B.coreSurface_eq]
      exact Or.inl ⟨_, ⟨(⟨u, mem_closedBall_zero_iff.mpr huSt.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨fun l => (huSt.2 l).le, rfl⟩, rfl⟩, rfl⟩
    have hxA : Φ₁₂ ((C i).disc.core x) ∈ A₂ := Or.inl ⟨_, mem_iUnion.mpr ⟨i, ⟨x, rfl⟩⟩, rfl⟩
    obtain ⟨z, _, hzW, hzEq, hΦ₃z, hv0, hust⟩ := hHit_in_Bcore _ hxA hyC
    have hzu : z + v = euc2ProdToEuc4 (u, 0) :=
      S_B.injOn_base
        ⟨(⟨(euc4ToEuc2Prod (z + v)).1, mem_closedBall_zero_iff.mpr hust.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          fun l => (hust.2 l).le, by dsimp [handleToEuc4]; rw [← hv0, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
        ⟨(⟨u, mem_closedBall_zero_iff.mpr huSt.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (huSt.2 l).le, rfl⟩
        (hΦ₃z.symm.trans hEq)
    have hcore : discCoreMap4D (C i).disc x.1 = (C i).disc.core x := (C i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have htr := hv_tr (eAf (Sum.inl i)) (eBf (Sum.inr ⟨u, huP⟩)) x.1 (by
      simp only [U₁, Equiv.symm_apply_apply]; exact ⟨z, hzW, by rw [hzEq]; exact congrArg Φ₁₂ hcore.symm⟩) 0 (by simp [U₂])
    have htr' : IsTransverseAt (fun y : Euc2 => inv_flat (Φ₁₂ (discCoreMap4D (C i).disc y)) + v)
        (fun _ : Euc2 => euc2ProdToEuc4 (u, 0)) x.1 0 := by simpa [f₁, f₂] using htr
    exact step1_transverse_const_right_ne htr' (by rw [hcore, ← hzEq, hleftf z hzW, hzu])
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyC
    have hxA : Φ₁₂ p ∈ A₂ := Or.inr ⟨p, hp, rfl⟩
    obtain ⟨z, _, hzW, hzEq, _, hv0, hust⟩ := hHit_in_Bcore _ hxA hyC
    have hp_in : p ∈ P_dp_in := ⟨hp, ⟨z, hzW, hzEq⟩⟩
    have htr := hv_tr (eAf (Sum.inr ⟨p, hp_in⟩)) (eBf (Sum.inl ())) 0 (by simp [U₁]) (euc4ToEuc2Prod (z + v)).1 (by simpa [U₂] using hust)
    have htr' : IsTransverseAt (fun _ : Euc2 => inv_flat (Φ₁₂ p) + v)
        (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) 0 (euc4ToEuc2Prod (z + v)).1 := by simpa [f₁, f₂] using htr
    exact step1_transverse_const_left_ne htr' (by rw [← hzEq, hleftf z hzW, ← hv0, euc2ProdToEuc4_euc4ToEuc2Prod])

end FlatBaseTransversality

end Poincare4DModern.Core
