import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeSingle4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 6b-ii): Multi-Handle Base Tubing Family Orchestration
(`OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeCaps4D`)

Stage 3 of BKKPR Lemma 17.4 base tubing: orchestrates `step1_l17_4_singleHandle_necks_and_targets`
and `step1_l17_4_singleCap_tube` across the full countable family via flat structures + `Classical.choice`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Stage 3**: Lemma 17.4 multi-handle base tubing across the full countable family! -/
theorem step1_l17_4_tube_aligned_caps_off_bases
    {K : Set M} {κ A : Type} {a : ℕ} {b : κ → FramedDiskBoundary M K}
    (G : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1)
    (Λ_B : ∀ k, Fin (G k).stage.toThickened.genus → ℝ) (hΛB0 : ∀ k j, 0 < Λ_B k j)
    (W : κ → Set M) (hW_open : ∀ k, IsOpen (W k)) (hW_K : ∀ k, Disjoint (W k) K)
    (hBody_pw : Pairwise fun k₁ k₂ => Disjoint (G k₁).bodyCarrier (G k₂).bodyCarrier)
    (ε δ_B' : (Σ k : κ, Fin (G k).stage.toThickened.genus) → ℝ)
    (b_ext : (Σ k : κ, Fin (G k).stage.toThickened.genus) → FramedDiskBoundary M K)
    (T_ext : ∀ h : Σ k : κ, Fin (G k).stage.toThickened.genus, SmoothModelGrope4D (b_ext h) (a + 1))
    (D_ext : ∀ h : Σ k : κ, Fin (G k).stage.toThickened.genus, SmoothCap4D (b_ext h))
    (Δ_ext : ∀ h : Σ k : κ, Fin (G k).stage.toThickened.genus, SmoothCap4D (b_ext h))
    (hε0 : ∀ h, 0 < ε h) (hδB'32 : ∀ h, δ_B' h ≤ 1 / 32)
    (hT_inter_D : ∀ h, SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map)
    (hD_inj : ∀ h, Set.InjOn (D_ext h).disc.framing Set.univ)
    (hD_sub_W : ∀ h, Set.range (D_ext h).disc.framing ⊆ W h.1)
    (hD_disj_otherSB : ∀ h₁ h₂, h₁ ≠ h₂ →
      Disjoint (Set.range (D_ext h₁).disc.framing) ((G h₂.1).childB h₂.2).stage.toThickened.thickening)
    (hD_disj_tor : ∀ h l,
      Disjoint (Set.range (D_ext h).disc.framing) (((G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D))
    (hD_eq : ∀ h (p : StandardHandle),
      (D_ext h).disc.framing p =
        (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε h) (gropeShiftBound (a + 1))
          (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (handleToEuc4 p))))
    (hD_hits : ∀ h (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
      let S_B := ((G h.1).childB h.2).stage
      let u_h := extMeridHitPt (ε h) (Λ_B h.1 h.2) (Real.sin (gropeShiftBound (a + 1)) / 8) s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
      1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
      (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) = S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface → (D_ext h).disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε h) (gropeShiftBound (a + 1))
          (Real.sin (gropeShiftBound (a + 1)) / 8) (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h)
    (hΔ_sub_W : ∀ h, Set.range (Δ_ext h).disc.framing ⊆ W h.1)
    (hΔ_open_disj_D : ∀ h,
      Disjoint ((Δ_ext h).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range (D_ext h).disc.framing))
    (hΔ_disj_SB : ∀ (h₁ h₂ : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (Δ_ext h₁).disc.framing)
        ((G h₂.1).childB h₂.2).stage.toThickened.thickening)
    (O_SB : (Σ k : κ, Fin (G k).stage.toThickened.genus) → Set M)
    (hOSB_open : ∀ h, IsOpen (O_SB h))
    (hOSB_th : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      ((G h.1).childB h.2).stage.toThickened.thickening ⊆ O_SB h)
    (hOSB_sub_W : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus), O_SB h ⊆ W h.1)
    (hOSB_pw : Pairwise fun h₁ h₂ => Disjoint (O_SB h₁) (O_SB h₂))
    (hOSB_lf : LocallyFinite O_SB)
    (Z_forb Z_stage : Set M) (hZforb_cl : IsClosed Z_forb) (hZstage_cl : IsClosed Z_stage)
    (hZstage_eq : Z_stage = ⋃ k : κ, (G k).stage.toThickened.thickening)
    (hZforb_disj_core : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint Z_forb ((G h.1).childB h.2).stage.toThickened.coreSurface)
    (hD_disj_Z : ∀ h, Disjoint (Set.range (D_ext h).disc.framing) (Z_forb ∪ Z_stage))
    (hΔ_disj_Z : ∀ h, Disjoint (Set.range (Δ_ext h).disc.framing) (Z_forb ∪ Z_stage))
    {b_A : A → FramedDiskBoundary M K} (C_A3 : ∀ α : A, SmoothCap4D (b_A α))
    (hCA_bdy_sub_Zforb : ∀ α, Set.range (b_A α).map ⊆ Z_forb)
    (hCA_bdy_disj_SB : ∀ (α : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (b_A α).map) ((G h.1).childB h.2).stage.toThickened.thickening)
    (hCA_open_disj_Z : ∀ α, Disjoint ((C_A3 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Z_forb ∪ Z_stage))
    (hCA_disj_Dext : ∀ α h, Disjoint (Set.range (C_A3 α).disc.framing) (Set.range (D_ext h).disc.framing))
    (hCA_disj_Δext : ∀ α h, Disjoint (Set.range (C_A3 α).disc.framing) (Set.range (Δ_ext h).disc.framing))
    (hCA_disj_basis : ∀ (α : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      Disjoint (Set.range (C_A3 α).disc.core)
        (step1_surfaceBasisCoreSet ((G h.1).childB h.2).stage))
    (hCA_base : ∀ (α : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus) (x : ClosedD2),
      (C_A3 α).disc.core x ∈ ((G h.1).childB h.2).stage.toThickened.coreSurface →
      ∃ u ∈ strictRootPuncturedBase ((G h.1).childB h.2).stage.toThickened.genus,
        ((G h.1).childB h.2).stage.baseMap (euc2ProdToEuc4 (u, 0)) = (C_A3 α).disc.core x)
    (hCA_tr : ∀ (α : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus) (x : ClosedD2) (u : Euc2),
      u ∈ strictRootPuncturedBase ((G h.1).childB h.2).stage.toThickened.genus →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_A3 α).disc)
        (fun w : Euc2 => ((G h.1).childB h.2).stage.baseMap (euc2ProdToEuc4 (w, 0))) x.1 u)
    (hCA_finHits : ∀ (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
      {p : A × ClosedD2 | (C_A3 p.1).disc.core p.2 ∈ ((G h.1).childB h.2).stage.toThickened.coreSurface}.Finite)
    (hCA_injHits : ∀ (α₁ α₂ : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus) (x₁ x₂ : ClosedD2),
      (C_A3 α₁).disc.core x₁ ∈ ((G h.1).childB h.2).stage.toThickened.coreSurface →
      (C_A3 α₁).disc.core x₁ = (C_A3 α₂).disc.core x₂ → α₁ = α₂ ∧ x₁ = x₂)
    (hCA_finH : ∀ α, {h | (Set.range (C_A3 α).disc.framing ∩ O_SB h).Nonempty}.Finite)
    (hCA_finA : ∀ h, {α | (Set.range (C_A3 α).disc.framing ∩ O_SB h).Nonempty}.Finite) :
    ∃ C_A4 : ∀ α : A, SmoothCap4D (b_A α),
      (∀ α, Set.range (C_A4 α).disc.framing ⊆
        Set.range (C_A3 α).disc.framing ∪
          ⋃ (h : Σ k : κ, Fin (G k).stage.toThickened.genus)
            (_ : (Set.range (C_A3 α).disc.framing ∩ O_SB h).Nonempty), W h.1) ∧
      (∀ α, (C_A4 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C_A3 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪
          ⋃ (h : Σ k : κ, Fin (G k).stage.toThickened.genus)
            (_ : (Set.range (C_A3 α).disc.framing ∩ O_SB h).Nonempty), W h.1) ∧
      (∀ (α : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        Disjoint (Set.range (C_A4 α).disc.framing) ((G h.1).childB h.2).stage.toThickened.coreSurface) ∧
      (∀ (α : A) (h : Σ k : κ, Fin (G k).stage.toThickened.genus),
        Disjoint (Set.range (C_A4 α).disc.framing) (step1_surfaceBasisCoreSet ((G h.1).childB h.2).stage)) ∧
      (∀ α, Disjoint ((C_A4 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Z_forb ∪ Z_stage)) := by
  classical
  let H := Σ k : κ, Fin (G k).stage.toThickened.genus
  let S_B (h : H) : SmoothModelSurfaceStage4D ((G h.1).stage.toThickened.basisB h.2) := ((G h.1).childB h.2).stage
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let Z_core : Set M := ⋃ h : H, (S_B h).toThickened.coreSurface
  have hZcore_cl : IsClosed Z_core :=
    (hOSB_lf.subset fun h => (S_B h).toThickened.coreSurface_subset.trans (hOSB_th h)).isClosed_iUnion
      fun h => (S_B h).toThickened.isCompact_coreSurface.isClosed
  let Z_basis : Set M := ⋃ h : H, step1_surfaceBasisCoreSet (S_B h)
  have hBasis_sub_th (h : H) : step1_surfaceBasisCoreSet (S_B h) ⊆ (S_B h).toThickened.thickening :=
    iUnion_subset fun l => iUnion_subset fun side => basisCoreTransport_range_subset_thickening (S_B h) l side
  have hZbasis_cl : IsClosed Z_basis :=
    (hOSB_lf.subset fun h => (hBasis_sub_th h).trans (hOSB_th h)).isClosed_iUnion
      fun h => (step1_isCompact_surfaceBasisCoreSet (S_B h)).isClosed
  have hD_disj_basis (h₁ h₂ : H) : Disjoint (Set.range (D_ext h₁).disc.framing) (step1_surfaceBasisCoreSet (S_B h₂)) := by
    by_cases heq : h₁ = h₂
    · subst heq; exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun side =>
        (hD_disj_tor h₁ l).mono_right (basisCoreTransport_range_subset_torus (S_B h₁) l side)
    · exact (hD_disj_otherSB h₁ h₂ heq).mono_right (hBasis_sub_th h₂)
  have hSB_sdiff_disj_Zstage (h : H) :
      Disjoint ((S_B h).toThickened.thickening \ Set.range ((G h.1).stage.toThickened.basisB h.2).map) Z_stage := by
    rw [hZstage_eq]; refine disjoint_iUnion_right.mpr fun k => Set.disjoint_left.mpr fun y ⟨hySB, hyNotB⟩ hyS => ?_
    by_cases hk : k = h.1
    · rw [hk] at hyS
      have hmem : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childB h.2) ∩ (G h.1).stage.toThickened.thickening :=
        ⟨by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB, hyS⟩
      rw [(G h.1).childB_inter_stage h.2] at hmem; exact hyNotB hmem
    · exact Set.disjoint_left.mp (hBody_pw (Ne.symm hk))
        (subset_union_right (mem_iUnion.mpr ⟨h.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB⟩))
        (subset_union_left (subset_union_left hyS))
  -- Step 1: Thin every `C_A3 α` off `Z_basis` and prepare base hits via flat `Classical.choice`!
  have hThinA_ex : ∀ α : A, Nonempty (Step1ThinCapData (C_A3 α) Z_basis) := fun α => by
      obtain ⟨C', h1, h2, -, h3, h4⟩ := step1_smoothCap_thinNormal_disj_closed (C_A3 α) hZbasis_cl
        (disjoint_iUnion_right.mpr fun h => hCA_disj_basis α h)
        (disjoint_iUnion_right.mpr fun h => (hCA_bdy_disj_SB α h).mono_right (hBasis_sub_th h))
      exact ⟨{ cap := C', hrng := h1, hopen := h2, hcore := h3, hdisj := h4 }⟩
  obtain ⟨ThinA⟩ : Nonempty (∀ α : A, Step1ThinCapData (C_A3 α) Z_basis) :=
    ⟨fun α => Classical.choice (hThinA_ex α)⟩
  have hHitPts_fin (α : A) : {x : ClosedD2 | (C_A3 α).disc.core x ∈ Z_core}.Finite := by
    refine ((hCA_finH α).biUnion fun h _ => (hCA_finHits h).image Prod.snd).subset ?_
    intro x hx; rcases mem_iUnion.mp hx with ⟨h, hh⟩
    exact mem_iUnion₂.mpr ⟨h, ⟨(C_A3 α).disc.core x, (C_A3 α).disc.range_core_subset ⟨x, rfl⟩,
      hOSB_th h ((S_B h).toThickened.coreSurface_subset hh)⟩, (α, x), hh, rfl⟩
  let m_α (α : A) : ℕ := (hHitPts_fin α).toFinset.card
  obtain ⟨eX⟩ : Nonempty (∀ α : A, Fin (m_α α) ≃ {x : ClosedD2 // x ∈ (hHitPts_fin α).toFinset}) :=
    ⟨fun α => (Fintype.equivFinOfCardEq (Fintype.card_coe (hHitPts_fin α).toFinset)).symm⟩
  let x_cap (α : A) (k : Fin (m_α α)) : ClosedD2 := (eX α k).1
  have hxcap_inj (α : A) : Function.Injective (x_cap α) := fun k₁ k₂ hEq => (eX α).injective (Subtype.ext hEq)
  let h_cap (α : A) (k : Fin (m_α α)) : H := Classical.choose (mem_iUnion.mp ((hHitPts_fin α).mem_toFinset.mp (eX α k).2))
  have hhcap (α : A) (k : Fin (m_α α)) : (C_A3 α).disc.core (x_cap α k) ∈ (S_B (h_cap α k)).toThickened.coreSurface :=
    Classical.choose_spec (mem_iUnion.mp ((hHitPts_fin α).mem_toFinset.mp (eX α k).2))
  have hhcap_uniq (α : A) (k : Fin (m_α α)) (h : H)
      (hh : (C_A3 α).disc.core (x_cap α k) ∈ (S_B h).toThickened.coreSurface) : h_cap α k = h := by
    by_contra hne
    exact Set.disjoint_left.mp (hOSB_pw hne)
      (hOSB_th _ ((S_B _).toThickened.coreSurface_subset (hhcap α k)))
      (hOSB_th _ ((S_B _).toThickened.coreSurface_subset hh))
  have hxcap_open (α : A) (k : Fin (m_α α)) : ‖(x_cap α k : Euc2)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (x_cap α k).2) fun h1 => ?_
    let q : attachingRegion := ⟨(x_cap α k, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp (hCA_bdy_disj_SB α (h_cap α k)) ⟨q, ((C_A3 α).disc.agrees_boundary q).symm⟩
      ((S_B _).toThickened.coreSurface_subset (hhcap α k))
  have hPrepA_ex : ∀ α : A, Nonempty (Step1CapHitPrep (ThinA α).cap Z_core (x_cap α) (fun k => O_SB (h_cap α k))) := fun α => by
      obtain ⟨r_0, C_th, h1, h2, h3, h4, h5, h6, -, h7, h8, h9⟩ :=
        step1_cap_prepare_base_hits (ThinA α).cap Z_core hZcore_cl
          (disjoint_iUnion_right.mpr fun h => (hCA_bdy_disj_SB α h).mono_right (S_B h).toThickened.coreSurface_subset)
          (x_cap α) (hxcap_inj α)
          (fun u hu => by
            rw [(ThinA α).hcore u] at hu
            have hm := (hHitPts_fin α).mem_toFinset.mpr hu
            exact ⟨(eX α).symm ⟨u, hm⟩, (congrArg Subtype.val ((eX α).apply_symm_apply ⟨u, hm⟩)).symm⟩)
          (fun k => O_SB (h_cap α k)) (fun k => hOSB_open _)
          (fun k => by rw [(ThinA α).hcore]; exact hOSB_th _ ((S_B _).toThickened.coreSurface_subset (hhcap α k)))
          (hxcap_open α)
      exact ⟨{ r_0 := r_0, C_th := C_th, hr0_pos := h1, hr0_in := h2, hr0_disj := h3,
               hcore := h4, hrng := h5, hopen := h6, hinj := h7, hO := h8, hfar := h9 }⟩
  obtain ⟨PrepA⟩ : Nonempty (∀ α : A, Step1CapHitPrep (ThinA α).cap Z_core (x_cap α) (fun k => O_SB (h_cap α k))) :=
    ⟨fun α => Classical.choice (hPrepA_ex α)⟩
  have hCth_core (α : A) (u : ClosedD2) : (PrepA α).C_th.disc.core u = (C_A3 α).disc.core u :=
    ((PrepA α).hcore u).trans ((ThinA α).hcore u)
  have hCth_tr (α : A) (h : H) (x : ClosedD2) (u : Euc2) (hu : u ∈ strictRootPuncturedBase (S_B h).toThickened.genus) :
      IsManifoldTransverseAt 4 (discCoreMap4D (PrepA α).C_th.disc)
        (fun w : Euc2 => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) x.1 u := by
    intro hEq
    have hCoreEq : (C_A3 α).disc.core x = (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) := by
      rw [← hCth_core α x]; exact ((PrepA α).C_th.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq
    have hxlt : ‖(x : Euc2)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 => ?_
      let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      have hth : (S_B h).baseMap (euc2ProdToEuc4 (u, 0)) ∈ (S_B h).toThickened.thickening := by
        rw [(S_B h).thickening_eq]
        exact Or.inl ⟨euc2ProdToEuc4 (u, 0), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hu.2 l).le, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hCA_bdy_disj_SB α h) ⟨q, ((C_A3 α).disc.agrees_boundary q).symm.trans hCoreEq⟩ hth
    have hEv : discCoreMap4D (PrepA α).C_th.disc =ᶠ[𝓝 x.1] discCoreMap4D (C_A3 α).disc := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxlt)] with w hw
      let wD : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw⟩
      exact ((PrepA α).C_th.disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        ((hCth_core α wD).trans ((C_A3 α).disc.extMap_eq (wD, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hPt : discCoreMap4D (PrepA α).C_th.disc x.1 = discCoreMap4D (C_A3 α).disc x.1 := hEv.eq_of_nhds
    have hTr := hCA_tr α h x u hu (hPt.symm.trans hEq)
    have hEvC : (chartAt Euc4 (discCoreMap4D (C_A3 α).disc x.1) ∘ discCoreMap4D (PrepA α).C_th.disc) =ᶠ[𝓝 x.1]
        (chartAt Euc4 (discCoreMap4D (C_A3 α).disc x.1) ∘ discCoreMap4D (C_A3 α).disc) :=
      hEv.mono fun w hw => congrArg (chartAt Euc4 (discCoreMap4D (C_A3 α).disc x.1)) hw
    dsimp only; rw [hPt, hEvC.fderiv_eq]; exact hTr
  -- Step 2: Build `HData h : Step1HandleTubeData ...` for every handle `h : H`.
  have hHitsH_fin (h : H) : {p : (α : A) × Fin (m_α α) | h_cap p.1 p.2 = h}.Finite := by
    refine ((hCA_finA h).biUnion fun α _ => (Set.finite_univ (α := Fin (m_α α))).image (Sigma.mk α)).subset ?_
    rintro ⟨α, k⟩ hk
    exact mem_iUnion₂.mpr ⟨α, ⟨(C_A3 α).disc.core (x_cap α k), (C_A3 α).disc.range_core_subset ⟨x_cap α k, rfl⟩,
      hOSB_th h ((S_B h).toThickened.coreSurface_subset (hk ▸ hhcap α k))⟩, k, trivial, rfl⟩
  let m_h (h : H) : ℕ := (hHitsH_fin h).toFinset.card
  obtain ⟨eH⟩ : Nonempty (∀ h : H, Fin (m_h h) ≃ {p : (α : A) × Fin (m_α α) // p ∈ (hHitsH_fin h).toFinset}) :=
    ⟨fun h => (Fintype.equivFinOfCardEq (Fintype.card_coe (hHitsH_fin h).toFinset)).symm⟩
  let hitOf (h : H) (j : Fin (m_h h)) : (α : A) × Fin (m_α α) := (eH h j).1
  have hhitOf_h (h : H) (j : Fin (m_h h)) : h_cap (hitOf h j).1 (hitOf h j).2 = h :=
    (hHitsH_fin h).mem_toFinset.mp (eH h j).2
  have hhitOf_inj (h : H) : Function.Injective (hitOf h) := fun j₁ j₂ hEq => (eH h).injective (Subtype.ext hEq)
  let N_h (h : H) : ℕ := (hCA_finA h).toFinset.card
  obtain ⟨eCap⟩ : Nonempty (∀ h : H, Fin (N_h h) ≃ {α : A // α ∈ (hCA_finA h).toFinset}) :=
    ⟨fun h => (Fintype.equivFinOfCardEq (Fintype.card_coe (hCA_finA h).toFinset)).symm⟩
  let capOf (h : H) (i : Fin (N_h h)) : A := (eCap h i).1
  have hhitOf_core (h : H) (j : Fin (m_h h)) :
      (C_A3 (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2) ∈ (S_B h).toThickened.coreSurface := by
    have h' := hhcap (hitOf h j).1 (hitOf h j).2
    rwa [hhitOf_h h j] at h'
  let own_h (h : H) (j : Fin (m_h h)) : Fin (N_h h) :=
    (eCap h).symm ⟨(hitOf h j).1, (hCA_finA h).mem_toFinset.mpr
      ⟨(C_A3 (hitOf h j).1).disc.core (x_cap (hitOf h j).1 (hitOf h j).2),
        (C_A3 (hitOf h j).1).disc.range_core_subset ⟨_, rfl⟩,
        hOSB_th h ((S_B h).toThickened.coreSurface_subset (hhitOf_core h j))⟩⟩
  have hown_eq (h : H) (j : Fin (m_h h)) : capOf h (own_h h j) = (hitOf h j).1 :=
    congrArg Subtype.val ((eCap h).apply_symm_apply _)
  let u_s (h : H) (j : Fin (m_h h)) : Euc2 :=
    Classical.choose (hCA_base (hitOf h j).1 h (x_cap (hitOf h j).1 (hitOf h j).2) (hhitOf_core h j))
  have hus_spec (h : H) (j : Fin (m_h h)) :=
    Classical.choose_spec (hCA_base (hitOf h j).1 h (x_cap (hitOf h j).1 (hitOf h j).2) (hhitOf_core h j))
  have hHData_ex : ∀ h : H, Nonempty (Step1HandleTubeData (S_B h) (W h.1) (O_SB h) Z_core Z_forb Z_stage Z_basis
      (fun i => (PrepA (capOf h i)).C_th) (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2)
      (fun j => (PrepA (hitOf h j).1).r_0 (hitOf h j).2)) := fun h =>
    step1_l17_4_singleHandle_necks_and_targets (G h.1).stage h.2 (S_B h)
      (hε0 h) (hΛB0 h.1 h.2) (hδB'32 h) (T_ext h) (D_ext h) (Δ_ext h)
      (hT_inter_D h) (hD_inj h) (hD_eq h) (hD_hits h) (hΔ_open_disj_D h)
      (hW_open h.1) (hW_K h.1) (hOSB_open h) (hOSB_th h) (hOSB_sub_W h)
      hZcore_cl hZforb_cl hZstage_cl hZbasis_cl
      (subset_iUnion (fun h' => (S_B h').toThickened.coreSurface) h)
      (fun y ⟨hyO, hyC⟩ => by
        rcases mem_iUnion.mp hyC with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hOSB_pw heq)
            (hOSB_th h' ((S_B h').toThickened.coreSurface_subset hh')) hyO))
      (fun y ⟨hyO, hyB⟩ => by
        rcases mem_iUnion.mp hyB with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hOSB_pw heq) (hOSB_th h' (hBasis_sub_th h' hh')) hyO))
      (hZforb_disj_core h) (hSB_sdiff_disj_Zstage h) (hD_sub_W h) (hΔ_sub_W h)
      (Disjoint.union_right (hD_disj_Z h) (disjoint_iUnion_right.mpr fun h' => hD_disj_basis h h'))
      (fun y ⟨hyD, hyC⟩ => by
        rcases mem_iUnion.mp hyC with ⟨h', hh'⟩
        by_cases heq : h' = h
        · subst heq; exact hh'
        · exact False.elim (Set.disjoint_left.mp (hD_disj_otherSB h h' (Ne.symm heq)) hyD
            ((S_B h').toThickened.coreSurface_subset hh')))
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun h' => (hΔ_disj_SB h h').mono_right (S_B h').toThickened.coreSurface_subset)
        ((hΔ_disj_Z h).mono_right subset_union_left))
        ((hΔ_disj_Z h).mono_right subset_union_right))
        (disjoint_iUnion_right.mpr fun h' => (hΔ_disj_SB h h').mono_right (hBasis_sub_th h')))
      (fun i => (PrepA (capOf h i)).C_th)
      (fun i => (hCA_disj_Dext (capOf h i) h).mono_left ((PrepA _).hrng.trans (ThinA _).hrng))
      (fun i => (hCA_disj_Δext (capOf h i) h).mono_left ((PrepA _).hrng.trans (ThinA _).hrng))
      (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2) (u_s h)
      (fun j => (PrepA (hitOf h j).1).r_0 (hitOf h j).2)
      (fun j => (PrepA _).hr0_pos _) (fun j => (PrepA _).hr0_in _)
      (fun j₁ j₂ hne hown => by
        have hαEq : (hitOf h j₁).1 = (hitOf h j₂).1 := by rw [← hown_eq h j₁, ← hown_eq h j₂, hown]
        rcases h1 : hitOf h j₁ with ⟨α₁, k₁⟩; rcases h2 : hitOf h j₂ with ⟨α₂, k₂⟩
        rw [h1, h2] at hαEq; dsimp only at hαEq; subst hαEq
        have hsep : 6 * (PrepA α₁).r_0 k₁ + 6 * (PrepA α₁).r_0 k₂ < ‖(x_cap α₁ k₁ : Euc2) - (x_cap α₁ k₂ : Euc2)‖ :=
          (PrepA α₁).hr0_disj fun hk => hne (hhitOf_inj h (by rw [h1, h2, hk]))
        simpa only [h1, h2] using hsep)
      (fun j => (hus_spec h j).1)
      (fun j₁ j₂ hEq => by
        have hc : (C_A3 (hitOf h j₁).1).disc.core (x_cap (hitOf h j₁).1 (hitOf h j₁).2) =
            (C_A3 (hitOf h j₂).1).disc.core (x_cap (hitOf h j₂).1 (hitOf h j₂).2) := by
          rw [← (hus_spec h j₁).2, ← (hus_spec h j₂).2]
          exact congrArg (fun w => (S_B h).baseMap (euc2ProdToEuc4 (w, 0))) hEq
        obtain ⟨hα12, hx12⟩ := hCA_injHits _ _ h _ _ (hhitOf_core h j₁) hc
        apply hhitOf_inj h
        rcases h1 : hitOf h j₁ with ⟨α₁, k₁⟩; rcases h2 : hitOf h j₂ with ⟨α₂, k₂⟩
        rw [h1, h2] at hα12 hx12; dsimp only at hα12 hx12; subst hα12
        exact congrArg (Sigma.mk α₁) (hxcap_inj α₁ hx12))
      (fun j => by rw [hown_eq h j, hCth_core, (hus_spec h j).2])
      (fun j => by rw [hown_eq h j]; exact hCth_tr _ h _ _ (hus_spec h j).1)
      (fun i x hx => by
        rw [hCth_core] at hx
        have hm := (hHitPts_fin (capOf h i)).mem_toFinset.mpr (mem_iUnion.mpr ⟨h, hx⟩)
        let k := (eX (capOf h i)).symm ⟨x, hm⟩
        have hxk : x_cap (capOf h i) k = x := congrArg Subtype.val ((eX (capOf h i)).apply_symm_apply ⟨x, hm⟩)
        let p : (α : A) × Fin (m_α α) := ⟨capOf h i, k⟩
        have hpm : p ∈ (hHitsH_fin h).toFinset :=
          (hHitsH_fin h).mem_toFinset.mpr (hhcap_uniq (capOf h i) k h (hxk.symm ▸ hx))
        let j := (eH h).symm ⟨p, hpm⟩
        have hj : hitOf h j = p := congrArg Subtype.val ((eH h).apply_symm_apply ⟨p, hpm⟩)
        refine ⟨j, (eCap h).injective (Subtype.ext (by change capOf h (own_h h j) = capOf h i; rw [hown_eq h j, hj])), ?_⟩
        rw [hj]; exact hxk.symm)
      (fun i => by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hCore
        refine Set.disjoint_left.mp (PrepA (capOf h i)).hfar ⟨p, fun k => ?_, rfl⟩ (mem_iUnion.mpr ⟨h, hCore⟩)
        by_cases hkh : h_cap (capOf h i) k = h
        · let q : (α : A) × Fin (m_α α) := ⟨capOf h i, k⟩
          have hqm : q ∈ (hHitsH_fin h).toFinset := (hHitsH_fin h).mem_toFinset.mpr hkh
          let j := (eH h).symm ⟨q, hqm⟩
          have hj : hitOf h j = q := congrArg Subtype.val ((eH h).apply_symm_apply ⟨q, hqm⟩)
          have h1 := hp j ((eCap h).injective (Subtype.ext (by change capOf h (own_h h j) = capOf h i; rw [hown_eq h j, hj])))
          rwa [hj] at h1
        · by_contra hlt; push Not at hlt
          have hO : (PrepA (capOf h i)).C_th.disc.framing p ∈ O_SB (h_cap (capOf h i) k) := by
            rw [← (PrepA (capOf h i)).C_th.disc.extMap_eq]
            refine (PrepA (capOf h i)).hO k ⟨handleToEuc4 p, ⟨?_, ?_⟩, rfl⟩
            · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hlt, (PrepA (capOf h i)).hr0_pos k]
            · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
          exact Set.disjoint_left.mp (hOSB_pw hkh) hO (hOSB_th h ((S_B h).toThickened.coreSurface_subset hCore)))
  obtain ⟨HData⟩ : Nonempty (∀ h : H, Step1HandleTubeData (S_B h) (W h.1) (O_SB h) Z_core Z_forb Z_stage Z_basis
      (fun i => (PrepA (capOf h i)).C_th) (own_h h) (fun j => x_cap (hitOf h j).1 (hitOf h j).2)
      (fun j => (PrepA (hitOf h j).1).r_0 (hitOf h j).2)) :=
    ⟨fun h => Classical.choice (hHData_ex h)⟩
  -- Step 3: Run `step1_l17_4_singleCap_tube` per cap `α : A` via opaque `obtain`!
  have hRec (h₁ h₂ : H) (j₁ : Fin (m_h h₁)) (j₂ : Fin (m_h h₂)) (hh : h₁ = h₂)
      (hEq : hitOf h₁ j₁ = hitOf h₂ j₂) : (HData h₁).r_k j₁ = (HData h₂).r_k j₂ ∧ (HData h₁).ρ_k j₁ = (HData h₂).ρ_k j₂ := by
    subst hh; rw [hhitOf_inj h₁ hEq]; exact ⟨rfl, rfl⟩
  have hOutA_ex : ∀ α : A, Nonempty (Step1TubedCapOut (C_A3 α)
      (⋃ (h : H) (_ : (Set.range (C_A3 α).disc.framing ∩ O_SB h).Nonempty), W h.1) Z_core Z_basis Z_forb Z_stage) := fun α => by
      let j_of (k : Fin (m_α α)) : Fin (m_h (h_cap α k)) :=
        (eH (h_cap α k)).symm ⟨⟨α, k⟩, (hHitsH_fin (h_cap α k)).mem_toFinset.mpr rfl⟩
      have hj_hit (k : Fin (m_α α)) : hitOf (h_cap α k) (j_of k) = ⟨α, k⟩ :=
        congrArg Subtype.val ((eH (h_cap α k)).apply_symm_apply _)
      have hj_own (k : Fin (m_α α)) : capOf (h_cap α k) (own_h (h_cap α k) (j_of k)) = α := by
        rw [hown_eq, hj_hit k]
      have hMatch (k : Fin (m_α α)) (j' : Fin (m_h (h_cap α k))) (hown' : own_h (h_cap α k) j' = own_h (h_cap α k) (j_of k)) :
          ∃ k' : Fin (m_α α), hitOf (h_cap α k) j' = ⟨α, k'⟩ ∧
            (HData (h_cap α k)).r_k j' = (HData (h_cap α k')).r_k (j_of k') ∧
            (HData (h_cap α k)).ρ_k j' = (HData (h_cap α k')).ρ_k (j_of k') := by
        have hα' : (hitOf (h_cap α k) j').1 = α := by rw [← hown_eq, hown', hj_own k]
        have hEq_p : hitOf (h_cap α k) j' = ⟨α, hα' ▸ (hitOf (h_cap α k) j').2⟩ :=
          (show ∀ (p : (α : A) × Fin (m_α α)) (ha : p.1 = α), p = ⟨α, ha ▸ p.2⟩ from by
            rintro ⟨_, _⟩ rfl; rfl) _ hα'
        let k' : Fin (m_α α) := hα' ▸ (hitOf (h_cap α k) j').2
        have hhk' : h_cap α k' = h_cap α k := by have := hhitOf_h (h_cap α k) j'; rwa [hEq_p] at this
        have hPair := hRec (h_cap α k) (h_cap α k') j' (j_of k') hhk'.symm (hEq_p.trans (hj_hit k').symm)
        exact ⟨k', hEq_p, hPair.1, hPair.2⟩
      exact step1_l17_4_singleCap_tube (C_A3 α) (ThinA α).cap (PrepA α).C_th
        hZcore_cl hZforb_cl hZstage_cl hZbasis_cl
        (ThinA α).hrng (ThinA α).hopen (ThinA α).hdisj (PrepA α).hrng (PrepA α).hopen
        (hCA_bdy_sub_Zforb α) (hCA_open_disj_Z α)
        (x_cap α) (PrepA α).r_0 (fun k => (HData (h_cap α k)).r_k (j_of k))
        (fun k => (HData (h_cap α k)).ρ_k (j_of k)) (fun k => (HData (h_cap α k)).wScale (j_of k))
        (fun k => O_SB (h_cap α k)) (fun k => W (h_cap α k).1)
        (fun k => (HData (h_cap α k)).U_tube (j_of k)) (fun k => (HData (h_cap α k)).φ_tube (j_of k))
        (fun k => (HData (h_cap α k)).b_tgt (j_of k)) (fun k => (HData (h_cap α k)).D_tgt (j_of k))
        (PrepA α).hr0_pos (fun k => (HData _).hrk0 _)
        (fun k => by have h := (HData (h_cap α k)).hrk_lt (j_of k); rwa [hj_hit k] at h)
        (fun k => (HData _).hρk0 _) (fun k => (HData _).hρk1 _)
        (fun k => (HData _).hw0 _) (fun k => (HData _).hwMax _)
        (PrepA α).hr0_in (PrepA α).hr0_disj
        (fun k => hOSB_open _) (fun k => hOSB_sub_W _)
        (fun k y hy => mem_iUnion₂.mpr ⟨h_cap α k,
          ⟨(C_A3 α).disc.core (x_cap α k), (C_A3 α).disc.range_core_subset ⟨x_cap α k, rfl⟩,
            hOSB_th _ ((S_B _).toThickened.coreSurface_subset (hhcap α k))⟩, hy⟩)
        (fun k => hW_K _)
        (fun u hu => by
          rw [hCth_core α u] at hu; have hm := (hHitPts_fin α).mem_toFinset.mpr hu
          exact ⟨(eX α).symm ⟨u, hm⟩, (congrArg Subtype.val ((eX α).apply_symm_apply ⟨u, hm⟩)).symm⟩)
        (PrepA α).hinj (PrepA α).hO (PrepA α).hfar
        (fun k u v hlo hhi hv hZ => by
          rcases mem_iUnion.mp hZ with ⟨h', hh'⟩
          by_cases heq : h' = h_cap α k
          · subst heq; have h := (HData (h_cap α k)).hStart_near (j_of k) u v
            rw [hj_own k, hj_hit k] at h; exact h hlo hhi hv hh'
          · have hrk : (HData (h_cap α k)).r_k (j_of k) < (PrepA α).r_0 k / 4 := by
              have h := (HData (h_cap α k)).hrk_lt (j_of k); rwa [hj_hit k] at h
            have hO : (PrepA α).C_th.disc.extMap (euc2ProdToEuc4 (u, v)) ∈ O_SB (h_cap α k) :=
              (PrepA α).hO k ⟨euc2ProdToEuc4 (u, v),
                ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hhi, hrk, (PrepA α).hr0_pos k],
                 by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv.trans ((HData _).hρk1 _)⟩, rfl⟩
            exact Set.disjoint_left.mp (hOSB_pw heq) (hOSB_th h' ((S_B h').toThickened.coreSurface_subset hh')) hO)
        (fun k => (HData _).hUt_open _) (fun k => (HData _).hUt_sub _)
        (fun k => (HData _).hφ_cd _) (fun k => (HData _).hφ_bij _) (fun k => (HData _).hφ_inj _)
        (fun k z hz1 hz2 => by have h := (HData (h_cap α k)).hOuter (j_of k) z hz1 hz2; rwa [hj_own k, hj_hit k] at h)
        (fun k z hz1 hz2 => (HData (h_cap α k)).hInner (j_of k) z hz1 hz2)
        (fun k => (HData _).hTube_sub _)
        (fun k u v hu hv hge hρ => by
          have h1 := (HData (h_cap α k)).hStart_disj (j_of k) u v hu hv
          rw [hj_own k] at h1
          refine h1 (fun j' hown' => ?_) (fun j' hown' hle => ?_)
          · obtain ⟨k', hEq_p, hrk', -⟩ := hMatch k j' hown'; rw [hrk', hEq_p]; exact hge k'
          · obtain ⟨k', hEq_p, -, hρ'⟩ := hMatch k j' hown'; rw [hEq_p] at hle; rw [hρ']; exact hρ k' hle)
        (fun k => (HData _).hDtgt_sub _) (fun k => (HData _).hDtgt_tube _)
        (fun k => by have h := (HData (h_cap α k)).hDtgt_C (j_of k); rwa [hj_own k] at h)
  obtain ⟨OutA⟩ : Nonempty (∀ α : A, Step1TubedCapOut (C_A3 α)
      (⋃ (h : H) (_ : (Set.range (C_A3 α).disc.framing ∩ O_SB h).Nonempty), W h.1) Z_core Z_basis Z_forb Z_stage) :=
    ⟨fun α => Classical.choice (hOutA_ex α)⟩
  exact ⟨fun α => (OutA α).C_out, fun α => (OutA α).hrng, fun α => (OutA α).hopen,
    fun α h => (OutA α).hCB.mono_right ((subset_iUnion (fun h' => (S_B h').toThickened.coreSurface) h).trans subset_union_left),
    fun α h => (OutA α).hCB.mono_right ((subset_iUnion (fun h' => step1_surfaceBasisCoreSet (S_B h')) h).trans subset_union_right),
    fun α => (OutA α).hZS⟩

end Poincare4DModern.Core
