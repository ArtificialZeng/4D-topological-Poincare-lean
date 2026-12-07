import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_regularInterior_disj_towerAboveRoot
  fplus06c2_mapDiffeoRel_injective from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any open room containing the attaching region of a compact framed cap
contains a full outer annulus of sufficiently small radial width. -/
theorem cdxUltra3A_outerAnnulus_mem_open
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {O : Set M} (hO : IsOpen O) (hBdy : range b.map ⊆ O) :
    ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧ ∀ p : StandardHandle, s ≤ ‖(p.1 : Euc2)‖ →
      C.disc.framing p ∈ O := by
  let A : Set StandardHandle := C.disc.framing ⁻¹' Oᶜ
  have hA : IsCompact A := (hO.isClosed_compl.preimage C.disc.framing.continuous).isCompact
  by_cases hne : A.Nonempty
  · obtain ⟨p, hp, hmax⟩ := hA.exists_isMaxOn hne
      (continuous_subtype_val.comp continuous_fst).norm.continuousOn
    have hlt : ‖(p.1 : Euc2)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) ?_
      intro he
      exact hp (hBdy ⟨⟨p, mem_sphere_zero_iff_norm.mpr he⟩,
        (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr he⟩).symm⟩)
    let s := max (1 / 2 : ℝ) ((‖(p.1 : Euc2)‖ + 1) / 2)
    refine ⟨s, le_max_left _ _, max_lt (by norm_num) (by linarith), ?_⟩
    intro q hq
    by_contra hn
    have hm : ‖(q.1 : Euc2)‖ ≤ ‖(p.1 : Euc2)‖ := hmax hn
    have hs := (le_max_right (1 / 2 : ℝ) ((‖(p.1 : Euc2)‖ + 1) / 2)).trans hq
    linarith
  · refine ⟨1 / 2, le_rfl, by norm_num, ?_⟩
    intro p _
    by_contra hp
    exact hne ⟨p, hp⟩

set_option maxHeartbeats 2800000 in
/-- Finite cap push-down with pointwise exact outer-annulus preservation.
The new conclusion is maintained through each local general-position
perturbation and subsequent boundary-room-fixing diffeomorphism. -/
theorem cdxUltra3A_pushDown_preserving_annuli
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (r₃ : TowerStage .uncapped) (h₃ : r₃.Outlet → Tower)
    (hT_eq : T = Tower.attach r₃ h₃) (hT_adm : T.Admissible) (hT_sub : T.support ⊆ W_amb)
    {n : ℕ} {b_C : Fin n → FramedDiskBoundary M K_obs}
    (C : ∀ i : Fin n, SmoothCap4D (b_C i))
    (hC_inj : ∀ i, Function.Injective (C i).disc.framing)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C i₁).disc.framing) (Set.range (C i₂).disc.framing))
    {Ω_room Z_prot O_bdy : Set M}
    (hΩ_open : IsOpen Ω_room) (hT_Ω : Φ_emb '' T.support ⊆ Ω_room)
    (hObdy_open : IsOpen O_bdy) (hObdy_sub : ∀ i, Set.range (b_C i).map ⊆ O_bdy)
    (hObdy_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_act : Disjoint (closure Z_prot) (Φ_emb '' p1bStep2_towerActiveAboveRoot T))
    (hBdy_disj_T : ∀ i, Disjoint (Set.range (b_C i).map) (Φ_emb '' T.support)) :
    ∃ (C' : ∀ i : Fin n, SmoothCap4D (b_C i)),
      (∀ i, Function.Injective (C' i).disc.framing) ∧
      Pairwise (fun i₁ i₂ => Disjoint (Set.range (C' i₁).disc.framing) (Set.range (C' i₂).disc.framing)) ∧
      (∀ i, Set.range (C' i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C' i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
      (∀ i, ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧
        ∀ p : StandardHandle, s ≤ ‖(p.1 : Euc2)‖ → (C' i).disc.framing p = (C i).disc.framing p) ∧
      (∀ i, Disjoint (Set.range (C' i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)) ∧
      (∀ i, P1BStep2GoodSurfaceHits orient (C' i) r₃.surface Φ_emb) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAct_sub : p1bStep2_towerActiveAboveRoot T ⊆ p1bStep2_towerAboveRoot T :=
    p1bStep2_towerActiveAboveRoot_sub_aboveRoot hT_adm
  have hReg_disj_above : Disjoint (Φ_emb '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior))
      (Φ_emb '' p1bStep2_towerAboveRoot T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hy₁W : y₁ ∈ W_amb := by
      rcases hy₁ with ⟨x, hx, rfl⟩
      exact hT_sub (hT_eq ▸ Tower.stage h₃ (r₃.body ⟨x, hx.1.1, rfl⟩))
    have hy₂W : y₂ ∈ W_amb := by
      have hs : p1bStep2_towerAboveRoot T ⊆ T.support := by
        rw [hT_eq, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
      exact hT_sub (hs hy₂)
    have h12 : y₁ = y₂ := hΦ_inj hy₁W hy₂W hEq.symm
    exact Set.disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃ h₃ (hT_eq ▸ hT_adm))
      hy₁ (h12 ▸ (hT_eq ▸ hy₂))
  choose sO hsO_lo hsO_hi hsO using (fun i : Fin n => cdxUltra3A_outerAnnulus_mem_open (C i) hObdy_open (hObdy_sub i))
  -- Inductively push `C 0, ..., C (k - 1)` down `T` onto `r₃.surface`:
  have hLoop : ∀ k : ℕ, k ≤ n →
      ∃ C_k : ∀ i : Fin n, SmoothCap4D (b_C i),
        (∀ i, Function.Injective (C_k i).disc.framing) ∧
        Pairwise (fun i₁ i₂ => Disjoint (Set.range (C_k i₁).disc.framing) (Set.range (C_k i₂).disc.framing)) ∧
        (∀ i, Set.range (C_k i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_k i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
        (∀ i, ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧
          ∀ p : StandardHandle, s ≤ ‖(p.1 : Euc2)‖ → (C_k i).disc.framing p = (C i).disc.framing p) ∧
        (∀ i : Fin n, i.1 < k →
          Disjoint (Set.range (C_k i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T) ∧
          P1BStep2GoodSurfaceHits orient (C_k i) r₃.surface Φ_emb) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨C, hC_inj, hC_pw, fun _ => subset_union_left, fun _ _ _ hx => hx, fun _ => ⟨1 / 2, le_rfl, by norm_num, fun _ _ => rfl⟩, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkle
      obtain ⟨C_k, hCk_inj, hCk_pw, hCk_sub, hCk_Z, hCk_ann, hCk_done⟩ := ih (Nat.le_of_succ_le hkle)
      let i₀ : Fin n := ⟨k, hkle⟩
      -- Substep 1: Put `C_k i₀` into general position against `T` strictly inside `range (C_k i₀).disc.framing`!
      obtain ⟨C_gp, sGP, _, hsGP_hi, hCgp_inj, hCgp_sub, hCgp_ann, hCgp_gen, hCgp_good⟩ :=
        fplus_embeddedCap_genPos_with_tower orient hK_obs (C_k i₀) (hCk_inj i₀)
          hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub (hBdy_disj_T i₀)
      let C_mid : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        if h : i = i₀ then h ▸ C_gp else C_k i
      have hCmid_eq0 : C_mid i₀ = C_gp := by simp [C_mid]
      have hCmid_ne (i : Fin n) (hne : i ≠ i₀) : C_mid i = C_k i := by simp [C_mid, hne]
      have hCmid_sub_Ck (i : Fin n) : Set.range (C_mid i).disc.framing ⊆ Set.range (C_k i).disc.framing := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0]; exact hCgp_sub
        · rw [hCmid_ne i h]
      have hCmid_inj (i : Fin n) : Function.Injective (C_mid i).disc.framing := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0]; exact hCgp_inj
        · rw [hCmid_ne i h]; exact hCk_inj i
      have hCmid_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C_mid i₁).disc.framing) (Set.range (C_mid i₂).disc.framing) :=
        fun i₁ i₂ hne => (hCk_pw hne).mono (hCmid_sub_Ck i₁) (hCmid_sub_Ck i₂)
      -- Substep 2: Push `C_gp` down `T` onto `r₃.surface` fixing `Z_prot ∪ ⋃_{j < k} range (C_k j).core` and `O_keep ⊇ X_k`!
      let K_prev : Set M := ⋃ j : {j : Fin n // j.1 < k}, Set.range (C_k j.1).disc.core
      have hKprev_cpt : IsCompact K_prev :=
        isCompact_iUnion fun j => isCompact_range (C_k j.1).disc.core.continuous
      let Z_ext : Set M := Z_prot ∪ K_prev
      have hZext_disj_act : Disjoint (closure Z_ext) (Φ_emb '' p1bStep2_towerActiveAboveRoot T) := by
        rw [closure_union, hKprev_cpt.isClosed.closure_eq, disjoint_union_left]
        refine ⟨hZ_disj_act, disjoint_iUnion_left.mpr fun j =>
          (hCk_done j.1 j.2).1.mono_right (image_mono hAct_sub)⟩
      let X_ext : Set M := ⋃ j : {j : Fin n // j.1 < k}, (Set.range (C_k j.1).disc.core ∩ Φ_emb '' r₃.surface.image)
      have hXext_fin : X_ext.Finite :=
        Set.finite_iUnion fun j => ((hCk_done j.1 j.2).2.1.image (C_k j.1).disc.core).subset (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)
      have hXext_disj_above : Disjoint X_ext (Φ_emb '' p1bStep2_towerAboveRoot T) :=
        disjoint_iUnion_left.mpr fun j => hReg_disj_above.mono_left (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩
          obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := (hCk_done j.1 j.2).2.2 u huS
          exact ⟨r₃.surface.parametrization x, ⟨x, hx_reg, rfl⟩, hx_eq⟩)
      obtain ⟨Φ, C_pd, O_keep, _, hOk_open, hOk_sub, hΦ_out, hΦ_Zext, hΦ_Ok, _, _, _, hCpd_pt,
          _, _, _, hCpd_disjAbove, hCpd_goodS, _, _, _, _⟩ :=
        p1bStep2_pushDown_tower_to_root orient hW_open hΦ_cd hΦ_inj hΦ_reg T r₃ h₃ hT_eq hT_adm hT_sub
          C_gp hΩ_open hT_Ω hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left)
          (hK_Z.trans subset_union_left) hZext_disj_act hXext_fin hXext_disj_above hCgp_gen hCgp_good
      have hΦ_Zprot : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦ_Zext x (Or.inl hx)
      have hΦ_fix_all (i : Fin n) (p : attachingRegion) : Φ ((b_C i).map p) = (b_C i).map p :=
        hΦ_Zprot _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
      have hΦ_K_all (i : Fin n) : Disjoint (Φ '' Set.range (C_mid i).disc.framing) K_obs := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
        have hEq : Φ x = x := Φ.injective (hΦ_Zprot (Φ x) (hK_Z hK))
        exact Set.disjoint_left.mp (C_mid i).disc.disjoint_K hx (hEq ▸ hK)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C_mid i).mapDiffeoRel Φ (hΦ_K_all i) (hΦ_fix_all i)
      have hCnext_fr (i : Fin n) : Set.range (C_next i).disc.framing = Φ '' Set.range (C_mid i).disc.framing :=
        ((C_mid i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).1
      have hCnext_core_pt (i : Fin n) (u : ClosedD2) : (C_next i).disc.core u = Φ ((C_mid i).disc.core u) := rfl
      have hCnext_coreMap (i : Fin n) (u : Euc 2) : discCoreMap4D (C_next i).disc u = Φ (discCoreMap4D (C_mid i).disc u) := rfl
      refine ⟨C_next, fun i => fplus06c2_mapDiffeoRel_injective (C_mid i) (hCmid_inj i) Φ _ _,
        fun i₁ i₂ hne => by
          dsimp only; rw [hCnext_fr i₁, hCnext_fr i₂, Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
          exact Set.disjoint_left.mp (hCmid_pw hne) ha (Φ.injective hEq ▸ hb),
        fun i => ?_, fun i x hxZ hxNext => ?_, fun i => ?_, fun i hi => ?_⟩
      · rw [hCnext_fr i]
        rintro _ ⟨x, hx, rfl⟩
        by_cases hxΩ : x ∈ Ω_room
        · right
          by_contra hnout
          have h1 : Φ x = x := Φ.injective (hΦ_out (Φ x) hnout)
          exact hnout (h1.symm ▸ hxΩ)
        · rw [hΦ_out x hxΩ]
          exact hCk_sub i (hCmid_sub_Ck i hx)
      · rw [hCnext_fr i] at hxNext
        rcases hxNext with ⟨y, hy, hyEq⟩
        have hyx : y = x := Φ.injective (hyEq.trans (hΦ_Zprot x hxZ).symm)
        exact hCk_Z i x hxZ (hCmid_sub_Ck i (hyx ▸ hy))
      · obtain ⟨s, hsLo, hsHi, hsAnn⟩ := hCk_ann i
        let r := max (sO i) (max s sGP)
        refine ⟨r, (hsO_lo i).trans (le_max_left _ _),
          max_lt (hsO_hi i) (max_lt hsHi hsGP_hi), ?_⟩
        intro p hp
        have h1 : (C_k i).disc.framing p = (C i).disc.framing p :=
          hsAnn p ((le_max_left s sGP).trans ((le_max_right _ _).trans hp))
        have h2 : (C_mid i).disc.framing p = (C i).disc.framing p := by
          by_cases he : i = i₀
          · subst i
            rw [hCmid_eq0, hCgp_ann p ((le_max_right s sGP).trans ((le_max_right _ _).trans hp))]
            exact h1
          · rw [hCmid_ne i he]; exact h1
        change Φ ((C_mid i).disc.framing p) = _
        rw [h2]
        exact hΦ_Zprot _ (hObdy_Z (hsO i p ((le_max_left _ _).trans hp)))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i ≠ i₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          have hFix_core (u : ClosedD2) : (C_next i).disc.core u = (C_k i).disc.core u := by
            rw [hCnext_core_pt i u, hCmid_ne i hne]
            exact hΦ_Zext _ (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩⟩))
          have hRange_core : Set.range (C_next i).disc.core = Set.range (C_k i).disc.core := by
            ext y; simp [hFix_core]
          refine ⟨hRange_core ▸ (hCk_done i hlt).1, ?_, fun u hu => ?_⟩
          · have hSetEq : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image} =
                {u : ClosedD2 | (C_k i).disc.core u ∈ Φ_emb '' r₃.surface.image} := by
              ext u; simp [hFix_core]
            rw [hSetEq]; exact (hCk_done i hlt).2.1
          · rw [hFix_core u] at hu
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := (hCk_done i hlt).2.2 u hu
            have hu_Ok : (C_k i).disc.core u ∈ O_keep :=
              hOk_sub (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩, hu⟩))
            have hev : discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_k i).disc := by
              have h1 : discCoreMap4D (C_next i).disc = fun w => Φ (discCoreMap4D (C_k i).disc w) := by
                funext w; rw [hCnext_coreMap i w, hCmid_ne i hne]
              rw [h1]
              exact p1bStep2_diffeo_ev_eq_at (C_k i) Φ hOk_open hΦ_Ok hu_Ok
            refine ⟨huO, fun v hv => huniq v (by rwa [hFix_core v, hFix_core u] at hv),
              x, hx_reg, hx_eq.trans (hFix_core u).symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x hev]
        · have hi_eq : i = i₀ := Fin.ext heq
          subst hi_eq
          have hCoreEq : discCoreMap4D (C_next i₀).disc = discCoreMap4D C_pd.disc := by
            funext u; rw [hCnext_coreMap i₀ u, hCmid_eq0, hCpd_pt u]
          have hCorePt (u : ClosedD2) : (C_next i₀).disc.core u = C_pd.disc.core u := by
            rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreEq]
          have hRangeEq : Set.range (C_next i₀).disc.core = Set.range C_pd.disc.core := by
            ext y; simp [hCorePt]
          refine ⟨hRangeEq ▸ hCpd_disjAbove, ?_, fun u hu => ?_⟩
          · have hSetEq : {u : ClosedD2 | (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image} =
                {u : ClosedD2 | C_pd.disc.core u ∈ Φ_emb '' r₃.surface.image} := by
              ext u; simp [hCorePt]
            rw [hSetEq]; exact hCpd_goodS.1
          · rw [hCorePt u] at hu
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := hCpd_goodS.2 u hu
            refine ⟨huO, fun v hv => huniq v (by rwa [hCorePt v, hCorePt u] at hv),
              x, hx_reg, hx_eq.trans (hCorePt u).symm, ?_⟩
            rwa [hCoreEq]
  obtain ⟨C', hC'_inj, hC'_pw, hC'_sub, hC'_Z, hC'_ann, hC'_done⟩ := hLoop n le_rfl
  exact ⟨C', hC'_inj, hC'_pw, hC'_sub, hC'_Z, hC'_ann, fun i => (hC'_done i i.2).1, fun i => (hC'_done i i.2).2⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_outerAnnulus_mem_open
#print axioms Poincare4DModern.Core.cdxUltra3A_pushDown_preserving_annuli
