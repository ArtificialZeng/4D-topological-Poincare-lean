import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A1_CapGenPosAndRegClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Per-Handle Batch `cap7_gp⁺` Balanced Clearing Driver
(`OAI_SwarmP1BDirect_Step3_Close3A_04A2_ClearOneCap7Pos4D`)

Clears ANY generic balanced `SmoothCap4D b` (disjoint from `(T6 l).baseCarrier`, `K_keep`, and
`closure U_A2`) off an ENTIRE finite batch of `(+)`-side Stage-7 caps
`G : Fin m → SwarmLevel4OutletDisk` sharing ONE Stage-2 handle `(i₁, i₂)` of `T6` by chaining:
1. **`close3A_cap_genPos_against_fin_caps`**: puts `C` in simultaneous finite, simple, interior,
   4D-transverse, triple-point-free general position against ALL `G 0, ..., G (m - 1)` strictly
   inside `range C.disc.framing` (preserving exact `b`, `P1BStep2GenericCap`, `discSelfInterSignSum`,
   and `𝓝ˢ attachingCircle` collar germ).
2. **`close3A_push_one_cap7_to_r3`**: pushes ONE `G_j` down `G_j → r₆ → r₅ → r₄ → r₃` via a single
   ambient diffeomorphism `Φ = Φ₅ ∘ Φ₄ ∘ Φ₃ ∘ Φ₂` fixing `K_prot ∪ O_bdy ∪ OG.obstacleWExt` and an
   open neighborhood `O_X ⊇ X_keep` pointwise, preserving existing `P1BStep2GoodSurfaceHits` on `r₃`
   and exact general position with all remaining `G_k` (`k > j`).
3. **`close3A_clear_cap_off_handle_cap7Pos`**: thins `C` off `K_keep ∪ T6.baseCarrier ∪ closure U_A2`,
   runs (1), iterates (2) over `j = 0, ..., m - 1` (never entering `closure U_A2`!), and clears ALL
   accumulated hits on `r₃ = dec.r₃ i₁ i₂` in ONE shot via `hDS_r3` +
   `close3A_slide_and_clear_surface_hits_reg` (`Close3A_04A1`), emitting `C_out : SmoothCap4D b`
   preserving exact `b`, `P1BStep2GenericCap`, exact `discSelfInterSignSum`, exact `𝓝ˢ attachingCircle`
   germ, `K_keep ∪ T6.baseCarrier ∪ ⋃ j, range (G j).core` disjointness, and
   `range C_out.core ⊆ range C.core ∪ Ω_sub1E ∪ T6.Φ '' T6.W ∪ U_A2`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Finite-Family Cap General Position Inside Own Framing -/

section FinCapGenPos

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma close3A_exists_radius_lt_one_fin
    {K : Set ClosedD2} (hK_cpt : IsCompact K)
    (hK_open : ∀ u ∈ K, ‖(u : Euc2)‖ < 1) :
    ∃ R : ℝ, 1 / 2 < R ∧ R < 1 ∧ ∀ u ∈ K, ‖(u : Euc2)‖ < R := by
  by_cases hne : K.Nonempty
  · obtain ⟨u₀, hu₀K, hu₀max⟩ := hK_cpt.exists_isMaxOn hne
      (continuous_subtype_val.norm.continuousOn)
    have hlt : ‖(u₀ : Euc2)‖ < 1 := hK_open u₀ hu₀K
    let R : ℝ := max (3 / 4) ((‖(u₀ : Euc2)‖ + 1) / 2)
    refine ⟨R, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith), fun u hu => ?_⟩
    have hle : ‖(u : Euc2)‖ ≤ ‖(u₀ : Euc2)‖ := hu₀max hu
    have hlt' : ‖(u₀ : Euc2)‖ < (‖(u₀ : Euc2)‖ + 1) / 2 := by linarith
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt' (le_max_right _ _))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨3 / 4, by norm_num, by norm_num, fun u hu => (hne ▸ hu).elim⟩

set_option maxHeartbeats 2400000 in
/-- **Finite-Family Cap General Position Inside Own Framing (`close3A_cap_genPos_against_fin_caps`)**:
Perturbs a generic `C : SmoothCap4D b` strictly inside `range C.disc.framing` (preserving exact `b`,
`P1BStep2GenericCap`, `discSelfInterSignSum`, and `𝓝ˢ attachingCircle` germ) so that `C'` has
finitely many, simple, interior, 4D-transverse intersections with every `G j` (`j : Fin m`), AND
no triple points `(C', G j₁, G j₂)` for `j₁ ≠ j₂`! -/
theorem close3A_cap_genPos_against_fin_caps
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap orient C)
    {m : ℕ} {b_G : Fin m → FramedDiskBoundary M K_obs}
    (G : ∀ j : Fin m, SmoothCap4D (b_G j))
    (hG_fin : ∀ j₁ j₂ : Fin m,
      {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧ (G j₁).disc.core p.1 = (G j₂).disc.core p.2}.Finite)
    (hC_disj_Gbdy : ∀ j : Fin m,
      Disjoint (range C.disc.core) ((G j).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}))
    (hCbdy_disj_G : ∀ j : Fin m,
      Disjoint (C.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}) (range (G j).disc.core)) :
    ∃ C' : SmoothCap4D b,
      range C'.disc.framing ⊆ range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ j : Fin m, {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = (G j).disc.core p.2}.Finite) ∧
      (∀ j : Fin m, ∀ x y : ClosedD2, C'.disc.core x = (G j).disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D (G j).disc) x.1 y.1 ≠ 0) ∧
      (∀ j : Fin m, ∀ x y : ClosedD2, C'.disc.core x = (G j).disc.core y →
        ∀ v : ClosedD2, C'.disc.core v = C'.disc.core x → v = x) ∧
      (∀ j : Fin m, ∀ x y : ClosedD2, C'.disc.core x = (G j).disc.core y →
        ∀ w : ClosedD2, (G j).disc.core w = (G j).disc.core y → w = y) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        Disjoint (range C'.disc.core ∩ range (G j₁).disc.core) (range (G j₂).disc.core)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have hSelf_sign : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 :=
    fun x y hne hEq => by
      have hEq_m : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_m).mpr
        (hGen.transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq_m)
  -- Step 1: Compactness radius `R ∈ (1/2, 1)` enclosing all self-DPs of `C` and all `C ∩ G j` hits.
  let K_dom : Set ClosedD2 :=
    (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}) ∪
    (Prod.snd '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}) ∪
    (⋃ j : Fin m, C.disc.core ⁻¹' range (G j).disc.core)
  have hKdom_cpt : IsCompact K_dom :=
    ((hGen.dp_fin.image Prod.fst).isCompact.union (hGen.dp_fin.image Prod.snd).isCompact).union
      (isCompact_iUnion fun j =>
        ((isCompact_range (G j).disc.core.continuous).isClosed.preimage C.disc.core.continuous).isCompact)
  have hKdom_open : ∀ u ∈ K_dom, ‖(u : Euc2)‖ < 1 := by
    rintro u ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | huG)
    · exact (hGen.dp_open p.1.1 p.1.2 p.2.1 p.2.2 (fun h => hp.1 (Subtype.ext h))
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2)).1
    · exact (hGen.dp_open p.1.1 p.1.2 p.2.1 p.2.2 (fun h => hp.1 (Subtype.ext h))
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2)).2
    · obtain ⟨j, hj⟩ := mem_iUnion.mp huG
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) fun h1 =>
        Set.disjoint_left.mp (hCbdy_disj_G j) ⟨u, h1, rfl⟩ hj
  obtain ⟨R, hR_gt, hR_lt, hR_dom⟩ := close3A_exists_radius_lt_one_fin hKdom_cpt hKdom_open
  have hC_selfC : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R :=
    fun x y hne hEq =>
      ⟨hR_dom x (Or.inl (Or.inl ⟨(x, y), ⟨hne, hEq⟩, rfl⟩)),
       hR_dom y (Or.inl (Or.inr ⟨(x, y), ⟨hne, hEq⟩, rfl⟩))⟩
  have hC_GC : ∀ (j : Fin m) (x y : ClosedD2), C.disc.core x = (G j).disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 :=
    fun j x y hEq =>
      ⟨hR_dom x (Or.inr (mem_iUnion.mpr ⟨j, ⟨y, hEq.symm⟩⟩)),
       lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun h1 =>
         Set.disjoint_left.mp (hC_disj_Gbdy j) ⟨x, rfl⟩ ⟨y, h1, hEq.symm⟩⟩
  -- Step 2: Thin `C` by `ρ_C ∈ (0, 1]` to avoid `⋃ j, ∂(G j)`, then thin each `b_G j` by `ρ_G j ∈ (0, 1]`.
  let G_bdy : Set M := ⋃ j : Fin m, (G j).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}
  have hGbdy_cl : IsClosed G_bdy :=
    isClosed_iUnion_of_finite fun j =>
      ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image (G j).disc.core.continuous).isClosed
  obtain ⟨η_C, hηC_pos, hηC_spec⟩ := p1bStep3_compact_avoid_closed
    (F := fun zv : ClosedD2 × Euc2 => C.disc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (C.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hGbdy_cl fun x hx => by
      have h1 : C.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = C.disc.core x :=
        C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [h1] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hC_disj_Gbdy j) ⟨x, rfl⟩ hj
  let ρ_C : ℝ := min 1 (η_C / 2)
  have hρC0 : 0 < ρ_C := lt_min one_pos (half_pos hηC_pos)
  have hρC1 : ρ_C ≤ 1 := min_le_left _ _
  let C_thin := p1bStep3_thinDisc C.disc hρC0 hρC1
  have hCthin_disj_Gbdy : Disjoint (range C_thin.framing) G_bdy := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hGb
    have hv_lt : ‖ρ_C • p.2.1‖ < η_C := by
      rw [norm_smul, Real.norm_of_nonneg hρC0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, min_le_right (1 : ℝ) (η_C / 2), norm_nonneg p.2.1]
    have hEq : C_thin.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_C • p.2.1)) := by
      rw [← C_thin.extMap_eq p]
      change C.disc.extMap (scaleV4D ρ_C (handleToEuc4 p)) = _
      simp [scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq] at hGb; exact hηC_spec p.1 (ρ_C • p.2.1) hv_lt hGb
  have hCthin_cl : IsClosed (range C_thin.framing) := (isCompact_range C_thin.framing.continuous).isClosed
  have hρG_ex : ∀ j : Fin m, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ h0 : 0 < ρ, ∀ h1 : ρ ≤ 1,
        Disjoint (range C_thin.framing) (range (p1bStep3_thinBoundary (b_G j) h0 h1).map) := by
    intro j
    obtain ⟨η_G, hηG_pos, hηG_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : BoundaryS1 × Euc2 => (G j).disc.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((G j).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hCthin_cl fun u hu => by
        have h1 : (G j).disc.extMap (euc2ProdToEuc4 (u.1, 0)) = (G j).disc.core (boundaryS1ToD2 u) :=
          (G j).disc.extMap_eq (boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [h1] at hu
        exact Set.disjoint_left.mp hCthin_disj_Gbdy hu
          (mem_iUnion.mpr ⟨j, ⟨boundaryS1ToD2 u, mem_sphere_zero_iff_norm.mp u.2, rfl⟩⟩)
    refine ⟨min 1 (η_G / 2), lt_min one_pos (half_pos hηG_pos), min_le_left _ _, fun h0 h1 => ?_⟩
    rw [Set.disjoint_left]; rintro _ hC ⟨p, rfl⟩
    have hEq : (p1bStep3_thinBoundary (b_G j) h0 h1).map p =
        (G j).disc.extMap (euc2ProdToEuc4 (p.1.1.1, (min 1 (η_G / 2)) • p.1.2.1)) := by
      change (b_G j).map _ = _
      rw [← (G j).disc.agrees_boundary, ← (G j).disc.extMap_eq]; rfl
    rw [hEq] at hC
    have hv_lt : ‖(min 1 (η_G / 2)) • p.1.2.1‖ < η_G := by
      rw [norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, min_le_right (1 : ℝ) (η_G / 2), norm_nonneg p.1.2.1]
    exact hηG_spec ⟨p.1.1.1, p.2⟩ ((min 1 (η_G / 2)) • p.1.2.1) hv_lt hC
  choose ρ_G hρG0 hρG1 hCthin_disj_bGthin using hρG_ex
  -- Step 3: Finite avoidance set `Z_avoid = ⋃ j₁ j₂, {(G j₁) p.1 | (j₁, p.1) ≠ (j₂, p.2) ∧ G j₁ p.1 = G j₂ p.2}`.
  let Z_avoid : Set M :=
    ⋃ j₁ : Fin m, ⋃ j₂ : Fin m,
      (fun p : ClosedD2 × ClosedD2 => (G j₁).disc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧ (G j₁).disc.core p.1 = (G j₂).disc.core p.2}
  have hZ_fin : Z_avoid.Finite :=
    finite_iUnion fun j₁ => finite_iUnion fun j₂ => (hG_fin j₁ j₂).image _
  have hZ_central : ∀ x : ClosedD2, C_thin.core x ∈ Z_avoid → ‖x.1‖ < R := fun x hxZ => by
    rw [p1bStep3_thinDisc_core_eq] at hxZ
    obtain ⟨j₁, hj₁⟩ := mem_iUnion.mp hxZ
    obtain ⟨j₂, ⟨p, _, hpEq⟩⟩ := mem_iUnion.mp hj₁
    exact (hC_GC j₁ x p.1 hpEq.symm).1
  let E_thin : ∀ j : Fin m, CInfFramedDisc (p1bStep3_thinBoundary (b_G j) (hρG0 j) (hρG1 j)) :=
    fun j => p1bStep3_thinDisc (G j).disc (hρG0 j) (hρG1 j)
  let E_orig : ∀ j : Fin m, CInfFramedDisc (b_G j) := fun j => (G j).disc
  -- Step 4a: Collar shear making `C_thin` transverse to every `E_thin j` and avoiding `Z_avoid`.
  obtain ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, _,
      hD_tsh_selfC, hD_tsh_EC, _, hD_tsh_Z, ⟨e1_self, he1_self⟩, _, hD_tsh_E_tr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar orient
      (K_S := (∅ : Set M)) (mS := 0) Fin.elim0 E_thin hZ_fin C_thin
      (by linarith) hR_lt.le (fun l => l.elim0)
      (p1bStep3_thinDisc_bij_fderiv C.disc hρC0 hρC1 C.bij_fderiv)
      (fun x y hne hEq => hC_selfC x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
      (fun j x y hEq => by
        rw [p1bStep3_thinDisc_core_eq, p1bStep3_thinDisc_core_eq] at hEq
        exact hC_GC j x y hEq)
      (fun j => hCthin_disj_bGthin j (hρG0 j) (hρG1 j))
      hZ_central isClosed_empty (fun _ _ h => h)
      (fun x y hne hEq => by
        rw [p1bStep3_thinDisc_discCoreMap4D_eq]
        exact hSelf_sign x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
      (fun l => l.elim0) zero_lt_one
  -- Lift shear back to unthinned `C.disc`.
  let φ' : Euc2 → Euc2 := fun u => ρ_C • φ u
  have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.const_smul ρ_C
  have hφ'_supp : ∀ u : Euc2, r₀ < ‖u‖ → φ' u = 0 := fun u hu => by simp [φ', hφ_supp u hu]
  have hφ'_bd : ∀ u : Euc2, ‖φ' u‖ ≤ 1 / 4 := fun u => by
    dsimp only [φ']; rw [norm_smul, Real.norm_of_nonneg hρC0.le]
    nlinarith [hφ_bd u, hρC1, norm_nonneg (φ u)]
  let D₁ : CInfFramedDisc b :=
    collarShearDisc C.disc hr₀_pos hr₀_lt hR_lt.le φ' hφ'_cd hφ'_supp hφ'_bd C.bij_fderiv
  let D_tsh := collarShearDisc C_thin hr₀_pos hr₀_lt hR_lt.le φ hφ_cd hφ_supp hφ_bd
    (p1bStep3_thinDisc_bij_fderiv C.disc hρC0 hρC1 C.bij_fderiv)
  obtain ⟨_, hD₁_thin_fr, hD₁_core_eq, hD₁_map_eq⟩ :=
    p1bStep3_thinDisc_collarShear_eq C.disc hρC0 hρC1 C.bij_fderiv
      hr₀_pos hr₀_lt hR_lt.le φ hφ_cd hφ_supp hφ_bd
  have hD₁_sub : range D₁.framing ⊆ range C.disc.framing :=
    collarShearDisc_range_subset C.disc hr₀_pos hr₀_lt hR_lt.le φ' hφ'_cd hφ'_supp hφ'_bd _
  have hD₁_thin_sub : range (p1bStep3_thinDisc D₁ hρC0 hρC1).framing ⊆ range C_thin.framing := by
    rw [hD₁_thin_fr]
    exact collarShearDisc_range_subset C_thin hr₀_pos hr₀_lt hR_lt.le φ hφ_cd hφ_supp hφ_bd _
  have hD₁_openB : D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    collarShearDisc_openBase_subset C.disc hr₀_pos hr₀_lt hR_lt.le φ' hφ'_cd hφ'_supp hφ'_bd _
  have hD₁_ext : ∀ u v : Euc2, R ≤ ‖u‖ →
      D₁.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, v)) := fun _ _ hu =>
    collarShearDisc_extMap_eq_of_norm_ge C.disc hr₀_pos hr₀_lt hR_lt.le φ' hφ'_cd hφ'_supp hφ'_bd _ hu
  have hD₁_bij := collarShearDisc_bijective_fderiv C.disc hr₀_pos hr₀_lt hR_lt.le φ' hφ'_cd hφ'_supp hφ'_bd C.bij_fderiv
  have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R :=
    fun x y hne hEq => hD_tsh_selfC x y hne (by rwa [← hD₁_core_eq])
  have hD₁_EC : ∀ (j : Fin m) (x y : ClosedD2), D₁.core x = (E_orig j).core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 :=
    fun j x y hEq => hD_tsh_EC j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
  have hD₁_avoid_bdyE : ∀ (j : Fin m) (p : StandardHandle) (y : BoundaryS1),
      (p1bStep3_thinDisc D₁ hρC0 hρC1).framing p ≠ (E_orig j).core (boundaryS1ToD2 y) := fun j p y hEq =>
    Set.disjoint_left.mp hCthin_disj_Gbdy (hD₁_thin_sub ⟨p, rfl⟩)
      (hEq ▸ mem_iUnion.mpr ⟨j, ⟨boundaryS1ToD2 y, mem_sphere_zero_iff_norm.mp y.2, rfl⟩⟩)
  have hD₁_Z : Disjoint (range D₁.core) Z_avoid := by rw [hD₁_core_eq]; exact hD_tsh_Z
  let e1_self' : fab2DP C.disc ≃ fab2DP D₁ :=
    (Equiv.subtypeEquivRight fun p => by
      change (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2) ↔ (p.1 ≠ p.2 ∧ C_thin.core p.1 = C_thin.core p.2)
      dsimp only [C_thin]; rw [p1bStep3_thinDisc_core_eq]).trans
    (e1_self.trans (Equiv.subtypeEquivRight fun p => by
      change (p.1 ≠ p.2 ∧ D_tsh.core p.1 = D_tsh.core p.2) ↔ (p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2)
      rw [hD₁_core_eq]))
  have he1_self' : ∀ p : fab2DP C.disc,
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) (e1_self' p).1.1.1 (e1_self' p).1.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) p.1.1.1 p.1.2.1 := fun p => by
    dsimp only [e1_self', Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
    rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq C.disc hρC0 hρC1]
    exact he1_self ⟨p.1, p.2.1, by dsimp only [C_thin]; rw [p1bStep3_thinDisc_core_eq]; exact p.2.2⟩
  have hD₁_self_tr : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
    let q : fab2DP D₁ := ⟨(x, y), hne, hEq⟩
    have h := he1_self' (e1_self'.symm q)
    rw [e1_self'.apply_symm_apply q] at h; rw [h]
    exact hSelf_sign _ _ (e1_self'.symm q).2.1 (e1_self'.symm q).2.2
  have hD₁_E_tr : ∀ (j : Fin m) (x y : ClosedD2), D₁.core x = (E_orig j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
    rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (E_orig j) (hρG0 j) (hρG1 j)]
    exact hD_tsh_E_tr j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
  -- Step 4b: Eliminate all bad self-double-points `(D₁, D₁, D₁)` and `(D₁, D₁, G j)`!
  obtain ⟨D₂, hD₂_sub, _, _, hD₂_openB, hD₂_ext, hD₂_bij, hD₂_selfC, hD₂_EC, hD₂_Z,
      ⟨e2_self, he2_self⟩, hD₂_E_eq, hD₂_no3, hD₂_noE⟩ :=
    p1bStep3_eliminate_bad_self_dp_extMap orient E_orig hZ_fin D₁
      (by linarith) hR_lt.le hρC0 hρC1
      hD₁_bij hD₁_selfC hD₁_EC hD₁_avoid_bdyE hD₁_Z hD₁_self_tr hD₁_E_tr
  have hD₂_self_tr : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := fun x y hne hEq => by
    let q : fab2DP D₂ := ⟨(x, y), hne, hEq⟩
    have h := he2_self (e2_self.symm q)
    rw [e2_self.apply_symm_apply q] at h; rw [h]
    exact hD₁_self_tr _ _ (e2_self.symm q).2.1 (e2_self.symm q).2.2
  have hD₂_self_fin : (fab2DP D₂).Finite :=
    (p1bStep3_collar_stability_self orient D₂ hD₂_bij
      (fun x y hne hEq => ⟨(hD₂_selfC x y hne hEq).1.trans hR_lt, (hD₂_selfC x y hne hEq).2.trans hR_lt⟩)
      hD₂_self_tr).1
  have hD₂_si : discSelfInterSignSum orient D₂ = discSelfInterSignSum orient C.disc :=
    (fab2_selfInterSignSum_eq_of_engine_equiv orient hGen.dp_fin hD₂_self_fin
      (e1_self'.trans e2_self) (fun p => (he2_self (e1_self' p)).trans (he1_self' p))).symm
  have hD₂_G_tr : ∀ (j : Fin m) (x y : ClosedD2), D₂.core x = (G j).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D (G j).disc) x.1 y.1 ≠ 0 := fun j x y hEq => by
    obtain ⟨e2, he2⟩ := hD₂_E_eq j
    let q : {p : ClosedD2 × ClosedD2 | D₂.core p.1 = (G j).disc.core p.2} := ⟨(x, y), hEq⟩
    have h := he2 (e2.symm q)
    rw [e2.apply_symm_apply q] at h; rw [h]
    exact hD₁_E_tr j _ _ (e2.symm q).2
  have hD₂_G_fin : ∀ j : Fin m, {p : ClosedD2 × ClosedD2 | D₂.core p.1 = (G j).disc.core p.2}.Finite := fun j =>
    (p1bStep3_collar_stability_disc orient D₂ hD₂_bij (G j).disc
      (fun x y hEq => ⟨(hD₂_EC j x y hEq).1.trans hR_lt, (hD₂_EC j x y hEq).2⟩)
      (hD₂_G_tr j)).1
  have hD₂_openB₀ : D₂.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hD₂_openB.trans hD₁_openB
  have hD₂_ext₀ : ∀ u v : Euc2, R ≤ ‖u‖ →
      D₂.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, v)) :=
    fun u v hu => (hD₂_ext u v hu).trans (hD₁_ext u v hu)
  let C' : SmoothCap4D b :=
    { disc := D₂
      bij_fderiv := hD₂_bij
      open_disj_bdy := C.open_disj_bdy.mono_left hD₂_openB₀ }
  refine ⟨C', hD₂_sub.trans hD₁_sub, hD₂_openB₀,
    { dp_open := fun u hu v hv hne hEq => by
        have h := hD₂_selfC ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
        exact ⟨h.1.trans hR_lt, h.2.trans hR_lt⟩
      transverse := fun u hu v hv hne hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp
          (hD₂_self_tr ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]))
      no_triple := fun u hu v hv w hw h12 h13 => by
        by_contra hnot; push Not at hnot
        exact hD₂_no3 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
          (fun h => hnot.1 (congrArg Subtype.val h))
          (fun h => hnot.2.1 (congrArg Subtype.val h))
          (fun h => hnot.2.2 (congrArg Subtype.val h))
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
          (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
      dp_fin := hD₂_self_fin },
    hD₂_si,
    p1bStep3_collar_of_extMap_eq_norm_ge hR_lt hD₂_ext₀,
    hD₂_G_fin,
    fun j x y hEq => ⟨(hD₂_EC j x y hEq).1.trans hR_lt, (hD₂_EC j x y hEq).2, hD₂_G_tr j x y hEq⟩,
    fun j x y hEq v hv => by
      by_contra hne
      exact hD₂_noE j x v y (Ne.symm hne) hv.symm hEq,
    fun j x y hEq w hw => by
      by_contra hne
      refine Set.disjoint_left.mp hD₂_Z ⟨x, rfl⟩ ?_
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨j, ⟨(y, w), ⟨?_, hw.symm⟩, hEq.symm⟩⟩⟩
      intro hpair; exact hne (congrArg Prod.snd hpair).symm,
    fun j₁ j₂ hne => Set.disjoint_left.mpr fun _ ⟨⟨x, hEq1⟩, ⟨y₁, hEq2⟩⟩ ⟨y₂, hEq3⟩ => by
      refine Set.disjoint_left.mp hD₂_Z ⟨x, rfl⟩ ?_
      refine mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨j₂, ⟨(y₁, y₂), ⟨?_, hEq2.trans hEq3.symm⟩, hEq2.trans hEq1.symm⟩⟩⟩
      intro hpair; exact hne (congrArg Prod.fst hpair)⟩

end FinCapGenPos

/-! ## Section 2 — Single-`cap7` Push-Down `G → r₆ → r₅ → r₄ → r₃` & Per-Handle Batch Clearing -/

section ClearHandleCap7Pos

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma close3A_goodHits_of_sdiff_empty
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (h : P1BStep3GoodSurfaceHitsSdiff P.orient C S Φ_emb ∅ ∅) :
    P1BStep2GoodSurfaceHits P.orient C S Φ_emb :=
  ⟨by simpa [sdiff_empty] using h.1, fun u hu => by
    obtain ⟨h1, h2, _, h3⟩ := h.2 u ⟨hu, notMem_empty _⟩
    exact ⟨h1, h2, h3⟩⟩

private lemma close3A_goodHits_of_disjoint
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (hDisj : Disjoint (range C.disc.core) (Φ_emb '' S.image)) :
    P1BStep2GoodSurfaceHits P.orient C S Φ_emb :=
  ⟨(Set.finite_empty.subset fun u hu => (Set.disjoint_left.mp hDisj ⟨u, rfl⟩ hu).elim),
    fun u hu => (Set.disjoint_left.mp hDisj ⟨u, rfl⟩ hu).elim⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma close3A_exists_open_closure_disjoint
    {A B : Set M} (hA_cpt : IsCompact A) (hB_cl : IsClosed B) (hAB : Disjoint A B) :
    ∃ U : Set M, IsOpen U ∧ A ⊆ U ∧ Disjoint (closure U) B := by
  have hpt : ∀ x ∈ A, ∃ Ux : Set M, IsOpen Ux ∧ x ∈ Ux ∧ Disjoint (closure Ux) B := by
    intro x hx
    have hxBc : x ∈ Bᶜ := Set.disjoint_left.mp hAB hx
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl x hxBc
    refine ⟨ball x (δ / 2), isOpen_ball, mem_ball_self (half_pos hδ0), ?_⟩
    exact Set.disjoint_left.mpr fun y hy hB =>
      hδ_sub (Metric.closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hy)) hB
  choose Ux hUx_o hUx_mem hUx_disj using hpt
  obtain ⟨F, hF_cov⟩ := hA_cpt.elim_finite_subcover (fun x : A => Ux x.1 x.2)
    (fun x => hUx_o x.1 x.2) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hUx_mem x hx⟩)
  refine ⟨⋃ x ∈ F, Ux x.1 x.2, isOpen_biUnion fun x _ => hUx_o x.1 x.2, hF_cov, ?_⟩
  have hcl : closure (⋃ x ∈ F, Ux x.1 x.2) ⊆ ⋃ x ∈ F, closure (Ux x.1 x.2) := by
    refine closure_minimal (iUnion₂_mono fun _ _ => subset_closure) ?_
    exact F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  exact Disjoint.mono_left hcl (disjoint_iUnion₂_left.mpr fun x _ => hUx_disj x.1 x.2)

omit [SecondCountableTopology M] in
private lemma close3A_thinNormal_into_open_with_collar
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V)
    (hCore_V : range C.disc.core ⊆ V) (hBdy_V : range b.map ⊆ V) :
    ∃ C' : SmoothCap4D b,
      range C'.disc.framing ⊆ V ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = discCoreMap4D C.disc u) ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S_att : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    ((isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact).image
      isEmbedding_handleToEuc4.continuous
  have hSatt_V : S_att ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, C.disc.extMap_eq]
    rw [C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩]
    exact hBdy_V (mem_range_self _)
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ :=
    hSatt_cpt.exists_thickening_subset_open (hVo.preimage C.disc.contMDiff_extMap.continuous) hSatt_V
  let R : ℝ := max (3 / 4) (1 - η₁ / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  let K_in : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R ×ˢ ({(0 : Euc2)} : Set Euc2))
  have hKin_cpt : IsCompact K_in :=
    ((isCompact_closedBall (0 : Euc2) R).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKin_V : K_in ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have hu1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans hR1.le
    change discCoreMap4D C.disc u ∈ V
    rw [discCoreMap4D_eq_core C.disc ⟨u, mem_closedBall_zero_iff.mpr hu1⟩]
    exact hCore_V (mem_range_self _)
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ :=
    hKin_cpt.exists_thickening_subset_open (hVo.preimage C.disc.contMDiff_extMap.continuous) hKin_V
  let ρ : ℝ := min 1 (η₂ / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη₂_pos)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let C' : SmoothCap4D b := C.thinNormal hρ0 hρ1 hR0 hR1
  have hFr_eq (p : StandardHandle) :
      C'.disc.framing p = C.disc.framing (p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1,
        mem_closedBall_zero_iff.mpr (by
          have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
          rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1])⟩) := by
    rw [← C'.disc.extMap_eq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) = _
    rw [← C.disc.extMap_eq]; congr 1
    simp [thinNormalMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨C', ?_, by rintro _ ⟨p, rfl⟩; exact ⟨_, (hFr_eq p).symm⟩,
    by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1, ?_⟩), hp, (hFr_eq p).symm⟩
      have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1],
    fun u => by
      change C'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hFr_eq]; simp [FramedImmersedDisc.core],
    fun u => by
      change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = _
      simp [discCoreMap4D, thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4],
    p1bStep3_collar_of_extMap_eq_norm_ge (R := (1 + R) / 2) (by linarith) fun u v hu => by
      change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, v))) = _
      simp [thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, thinNormalScale_eq_one hR1 hu]⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : ‖(p.1 : Euc2)‖ ≤ R
  · have hsc : thinNormalScale ρ R ‖(p.1 : Euc2)‖ = ρ := thinNormalScale_eq_rho hR1 hp
    rw [← C'.disc.extMap_eq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) ∈ V
    apply hη₂_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hp, rfl⟩, rfl⟩, ?_⟩
    have hpt : thinNormalMap4D ρ R (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ρ • p.2.1) := by
      simp [thinNormalMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsc]
    rw [hpt, dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
    nlinarith [h, min_le_right (1 : ℝ) (η₂ / 2), mem_closedBall_zero_iff.mp p.2.2, hη₂_pos]
  · push Not at hp
    have hu_pos : 0 < ‖(p.1 : Euc2)‖ := hR0.trans hp
    let q_u : ClosedD2 := ⟨‖(p.1 : Euc2)‖⁻¹ • p.1.1,
      mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne'])⟩
    have hqu1 : ‖(q_u : Euc2)‖ = 1 := by
      change ‖‖(p.1 : Euc2)‖⁻¹ • p.1.1‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    let q_v : ClosedD2 := ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1,
      mem_closedBall_zero_iff.mpr (by
        have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
        rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1])⟩
    rw [← C'.disc.extMap_eq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) ∈ V
    apply hη₁_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨handleToEuc4 (q_u, q_v), ⟨(q_u, q_v), hqu1, rfl⟩, ?_⟩
    have hpt : thinNormalMap4D ρ R (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, q_v.1) := by
      simp [thinNormalMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q_v]
    rw [hpt, handleToEuc4, dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le p.1.1 q_v.1 q_u.1 q_v.1
    rw [sub_self, norm_zero, add_zero] at h
    have hdiff : p.1.1 - q_u.1 = (1 - ‖(p.1 : Euc2)‖⁻¹) • p.1.1 := by
      change p.1.1 - ‖(p.1 : Euc2)‖⁻¹ • p.1.1 = _; rw [sub_smul, one_smul]
    have hd_eq : ‖p.1.1 - q_u.1‖ = 1 - ‖(p.1 : Euc2)‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
        have h1 : 1 ≤ ‖(p.1 : Euc2)‖⁻¹ := (one_le_inv₀ hu_pos).mpr (mem_closedBall_zero_iff.mp p.1.2)
        linarith), neg_sub, sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul]
    have hRge : 1 - η₁ / 2 ≤ R := le_max_right _ _
    linarith

private lemma close3A_goodHits_preserved_by_diffeo
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C C' : SmoothCap4D b} (Φ : SmoothDiffeo4D M)
    (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    (hCore_pt : ∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u))
    (hΦ_S : ∀ x ∈ Φ_emb '' S.image, Φ x = x)
    {O_hits : Set M} (hOh_o : IsOpen O_hits)
    (hHits_O : range C.disc.core ∩ Φ_emb '' S.image ⊆ O_hits)
    (hΦ_O : ∀ x ∈ O_hits, Φ x = x)
    (hGood : P1BStep2GoodSurfaceHits P.orient C S Φ_emb) :
    {u : ClosedD2 | C'.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} ∧
    range C'.disc.core ∩ Φ_emb '' S.image = range C.disc.core ∩ Φ_emb '' S.image ∧
    P1BStep2GoodSurfaceHits P.orient C' S Φ_emb := by
  have hCore_u : ∀ u : ClosedD2, C'.disc.core u = Φ (C.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCore_pt u.1
  have hmem_iff : ∀ u : ClosedD2, C'.disc.core u ∈ Φ_emb '' S.image ↔ C.disc.core u ∈ Φ_emb '' S.image := by
    intro u; rw [hCore_u u]
    constructor
    · intro h; exact (Φ.injective ((hΦ_S _ h).symm)) ▸ h
    · intro h; rwa [hΦ_S _ h]
  have hset_eq : {u : ClosedD2 | C'.disc.core u ∈ Φ_emb '' S.image} =
      {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} := Set.ext hmem_iff
  have hInter_eq : range C'.disc.core ∩ Φ_emb '' S.image = range C.disc.core ∩ Φ_emb '' S.image := by
    ext y; constructor
    · rintro ⟨⟨u, rfl⟩, hyS⟩
      have huS : C.disc.core u ∈ Φ_emb '' S.image := (hmem_iff u).mp hyS
      rw [hCore_u u, hΦ_S _ huS]
      exact ⟨⟨u, rfl⟩, huS⟩
    · rintro ⟨⟨u, rfl⟩, hyS⟩
      exact ⟨⟨u, (hCore_u u).trans (hΦ_S _ hyS)⟩, hyS⟩
  refine ⟨hset_eq, hInter_eq, hset_eq ▸ hGood.1, fun u hu => ?_⟩
  have huC : C.disc.core u ∈ Φ_emb '' S.image := (hmem_iff u).mp hu
  obtain ⟨hu_open, hu_uniq, x_s, hxs_reg, hxs_eq, hxs_sign⟩ := hGood.2 u huC
  have hCore_eq_u : C'.disc.core u = C.disc.core u := (hCore_u u).trans (hΦ_S _ huC)
  have hev : discCoreMap4D C'.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
    have h1 : (fun z => Φ (discCoreMap4D C.disc z)) =ᶠ[𝓝 u.1] discCoreMap4D C.disc :=
      p1bStep2_diffeo_ev_eq_at C Φ hOh_o hΦ_O (hHits_O ⟨⟨u, rfl⟩, huC⟩)
    exact (Filter.EventuallyEq.of_eq (funext hCore_pt)).trans h1
  refine ⟨hu_open, fun v hv => hu_uniq v (Φ.injective ((hCore_u v).symm.trans (hv.trans (hCore_u u)))),
    x_s, hxs_reg, hxs_eq.trans hCore_eq_u.symm, ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S Φ_emb x_s hev]
  exact hxs_sign

private lemma close3A_cap_gp_preserved_by_diffeo
    {K_obs : Set M} {b b_G : FramedDiskBoundary M K_obs}
    {C C' : SmoothCap4D b} (Φ : SmoothDiffeo4D M) (G : SmoothCap4D b_G)
    (hCore_pt : ∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u))
    (hΦ_G : ∀ x ∈ range G.disc.core, Φ x = x)
    {O_X : Set M} (hOX_o : IsOpen O_X)
    (hHits_O : range C.disc.core ∩ range G.disc.core ⊆ O_X)
    (hΦ_O : ∀ x ∈ O_X, Φ x = x)
    (hFin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = G.disc.core p.2}.Finite)
    (hTr : ∀ x y : ClosedD2, C.disc.core x = G.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D G.disc) x.1 y.1 ≠ 0)
    (hSC : ∀ x y : ClosedD2, C.disc.core x = G.disc.core y →
      ∀ v : ClosedD2, C.disc.core v = C.disc.core x → v = x)
    (hSG : ∀ x y : ClosedD2, C.disc.core x = G.disc.core y →
      ∀ w : ClosedD2, G.disc.core w = G.disc.core y → w = y) :
    range C'.disc.core ∩ range G.disc.core = range C.disc.core ∩ range G.disc.core ∧
    {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = G.disc.core p.2}.Finite ∧
    (∀ x y : ClosedD2, C'.disc.core x = G.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D G.disc) x.1 y.1 ≠ 0) ∧
    (∀ x y : ClosedD2, C'.disc.core x = G.disc.core y →
      ∀ v : ClosedD2, C'.disc.core v = C'.disc.core x → v = x) ∧
    (∀ x y : ClosedD2, C'.disc.core x = G.disc.core y →
      ∀ w : ClosedD2, G.disc.core w = G.disc.core y → w = y) := by
  have hCore_u : ∀ u : ClosedD2, C'.disc.core u = Φ (C.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hCore_pt u.1
  have heq_iff : ∀ x y : ClosedD2, C'.disc.core x = G.disc.core y ↔ C.disc.core x = G.disc.core y := fun x y => by
    rw [hCore_u x]; constructor
    · intro h; exact Φ.injective (h.trans (hΦ_G _ ⟨y, rfl⟩).symm)
    · intro h; rw [h]; exact hΦ_G _ ⟨y, rfl⟩
  have hInter_eq : range C'.disc.core ∩ range G.disc.core = range C.disc.core ∩ range G.disc.core := by
    ext z; constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      have hxy := (heq_iff x y).mp hy.symm
      rw [hCore_u x, hxy, hΦ_G _ ⟨y, rfl⟩]
      exact ⟨⟨x, hxy⟩, ⟨y, rfl⟩⟩
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      exact ⟨⟨x, (hCore_u x).trans (hΦ_G _ ⟨y, hy⟩)⟩, ⟨y, hy⟩⟩
  refine ⟨hInter_eq, by simpa only [heq_iff] using hFin, fun x y hxy => ?_,
    fun x y hxy v hv => hSC x y ((heq_iff x y).mp hxy) v (Φ.injective ((hCore_u v).symm.trans (hv.trans (hCore_u x)))),
    fun x y hxy w hw => hSG x y ((heq_iff x y).mp hxy) w hw⟩
  have hxy0 := (heq_iff x y).mp hxy
  obtain ⟨hx1, hy1, htr0⟩ := hTr x y hxy0
  have hev : discCoreMap4D C'.disc =ᶠ[𝓝 x.1] discCoreMap4D C.disc :=
    (Filter.EventuallyEq.of_eq (funext hCore_pt)).trans
      (p1bStep2_diffeo_ev_eq_at C Φ hOX_o hΦ_O (hHits_O ⟨⟨x, rfl⟩, ⟨y, hxy0.symm⟩⟩))
  refine ⟨hx1, hy1, ?_⟩
  rw [p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds P.orient hev EventuallyEq.rfl]
  exact htr0

set_option maxHeartbeats 3200000 in
/-- **Single-`cap7` Push-Down `G → r₆ → r₅ → r₄ → r₃` (`close3A_push_one_cap7_to_r3`)**:
Given a generic `SmoothCap4D b` already in finite, simple, interior, 4D-transverse general position
with `G` (attached at terminal `s` under `(i₁, i₂)` of `T6`), disjoint from
`T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image` and with existing `P1BStep2GoodSurfaceHits`
on `r₃ = dec.r₃ i₁ i₂`, produces a single ambient diffeomorphism `Φ` supported in
`Ω_sub1E ∪ T6.Φ '' T6.W` fixing `K_prot ∪ O_bdy ∪ OG.obstacleWExt` and an open `O_X ⊇ X_keep`
pointwise, clearing `G` completely and landing `P1BStep2GoodSurfaceHits` on `r₃`! -/
theorem close3A_push_one_cap7_to_r3
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol_l : ∀ i₁' : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁').support))
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (s : T6.tower.Terminal)
    (hs_handle : (⟨(dec.terminalToSigma s).1.1, (dec.terminalToSigma s).1.2.1⟩ :
      Σ a₁ : dec.r₁.Outlet, (dec.r₂ a₁).Outlet) = ⟨i₁, i₂⟩)
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary s) T6.Φ (T6.D_o s) (T6.U_mod s))
    (hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ u : Euc2, ‖u‖ < 1 → G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood_r3 : P1BStep2GoodSurfaceHits P.orient C (dec.r₃ i₁ i₂).surface T6.Φ)
    (hC_disj_base_sdiff : Disjoint (range C.disc.core)
      (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    (hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (hCG_transv : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (hCG_simple_C : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.core v = C.disc.core x → v = x)
    (hCG_simple_G : ∀ x y : ClosedD2, C.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_sub1E Ω_W O_bdy K_prot X_keep : Set M}
    (hΩs_open : IsOpen Ω_sub1E)
    (hG_Ωs : range G.disc.disc.core ⊆ Ω_sub1E)
    (hΩW_open : IsOpen Ω_W)
    (hΩW_h2 : T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ Ω_W)
    (hObdy_open : IsOpen O_bdy)
    (hObdy_bdy : range b.map ⊆ O_bdy)
    (hObdy_disj : Disjoint (closure O_bdy) (T6.baseCarrier ∪ range G.disc.disc.core))
    (hKprot_cl : IsClosed K_prot)
    (hKprot_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hCG_disj_Kprot : Disjoint (range C.disc.core ∩ range G.disc.disc.core) K_prot)
    (hKprot_disj_sBdy : Disjoint K_prot (T6.Φ '' (T6.tower.terminalBoundary s).support))
    (hKprot_disj_r6Reg : Disjoint K_prot
      (T6.Φ '' ((dec.r₆ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
        (dec.terminalToSigma s).1.2.2.1 (dec.terminalToSigma s).1.2.2.2.1
        (dec.terminalToSigma s).1.2.2.2.2).surface.parametrization ''
        (dec.r₆ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
        (dec.terminalToSigma s).1.2.2.1 (dec.terminalToSigma s).1.2.2.2.1
        (dec.terminalToSigma s).1.2.2.2.2).surface.sites.regularInterior)))
    (hKprot_disj_r345 : Disjoint K_prot
      (T6.Φ '' ((dec.r₅ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
          (dec.terminalToSigma s).1.2.2.1 (dec.terminalToSigma s).1.2.2.2.1).surface.image ∪
        (dec.r₄ (dec.terminalToSigma s).1.1 (dec.terminalToSigma s).1.2.1
          (dec.terminalToSigma s).1.2.2.1).surface.image ∪
        (dec.r₃ i₁ i₂).surface.image)))
    (hX_fin : X_keep.Finite)
    (hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (hX_disj_base : Disjoint X_keep T6.baseCarrier) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ x ∉ Ω_sub1E ∪ Ω_W, Φ x = x) ∧
      (∀ x ∈ K_prot ∪ O_bdy ∪ OG.obstacleWExt, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ Ω_sub1E ∪ Ω_W ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (range G.disc.disc.core) ∧
      Disjoint (range C'.disc.core) (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image) ∧
      P1BStep2GoodSurfaceHits P.orient C' (dec.r₃ i₁ i₂).surface T6.Φ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  -- Unpack the 6-level tower chain along `s`, identifying `(a₁, a₂) = (i₁, i₂)` cleanly via `cases`.
  rcases hσ : dec.terminalToSigma s with ⟨⟨a₁, a₂, i₃, i₄, i₅⟩, o_s⟩
  rw [hσ] at hs_handle hKprot_disj_r6Reg hKprot_disj_r345
  dsimp only at hs_handle hKprot_disj_r6Reg hKprot_disj_r345
  cases hs_handle
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  let r₄ := dec.r₄ i₁ i₂ i₃
  let r₅ := dec.r₅ i₁ i₂ i₃ i₄
  let r₆ := dec.r₆ i₁ i₂ i₃ i₄ i₅
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach r₄ (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach r₅ (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hsub_h1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hsub_h3 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃
  have hsub_h4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄
  have hsub_h5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support := congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ r₃.body.trans (Tower.stage _)
  have hR4_sub_h3 : r₄.surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ r₄.body.trans (Tower.stage _)
  have hR5_sub_h4 : r₅.surface.image ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ r₅.body.trans (Tower.stage _)
  have hR6_sub_h5 : r₆.surface.image ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ r₆.body.trans (Tower.stage _)
  have hR3_T : r₃.surface.image ⊆ T6.tower.support := (hR3_sub_h2.trans hsub_h2).trans hsub_h1
  have hR4_T : r₄.surface.image ⊆ T6.tower.support := ((hR4_sub_h3.trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR5_T : r₅.surface.image ⊆ T6.tower.support := (((hR5_sub_h4.trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR6_T : r₆.surface.image ⊆ T6.tower.support := ((((hR6_sub_h5.trans hsub_h5).trans hsub_h4).trans hsub_h3).trans hsub_h2).trans hsub_h1
  have hR3_W : r₃.surface.image ⊆ T6.W := hR3_T.trans hT_sub_W
  have hR4_W : r₄.surface.image ⊆ T6.W := hR4_T.trans hT_sub_W
  have hR5_W : r₅.surface.image ⊆ T6.W := hR5_T.trans hT_sub_W
  have hR6_W : r₆.surface.image ⊆ T6.W := hR6_T.trans hT_sub_W
  have hR6_ΩW : T6.Φ '' r₆.surface.image ⊆ Ω_W :=
    (image_mono ((hR6_sub_h5.trans hsub_h5).trans (hsub_h4.trans hsub_h3))).trans hΩW_h2
  have hR5_ΩW : T6.Φ '' r₅.surface.image ⊆ Ω_W :=
    (image_mono ((hR5_sub_h4.trans hsub_h4).trans hsub_h3)).trans hΩW_h2
  have hR4_ΩW : T6.Φ '' r₄.surface.image ⊆ Ω_W :=
    (image_mono (hR4_sub_h3.trans hsub_h3)).trans hΩW_h2
  have hW_disj_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hO => H5.U_sub_ext l (T6.image_sub hx) hO
  have hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt :=
    G.disc.disc.disjoint_K.mono_left G.disc.disc.range_core_subset
  obtain ⟨hR34_inter, hR34_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₃ i₃ (dec.eq₄ i₁ i₂ i₃)
  obtain ⟨hR45_inter, hR45_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₄ i₄ (dec.eq₅ i₁ i₂ i₃ i₄)
  obtain ⟨hR56_inter, hR56_germ⟩ := p1bStep3_attach_child_inter_and_germ ha₅ i₅ (dec.eq₆ i₁ i₂ i₃ i₄ i₅)
  have htb_germ_s : SameBoundaryGerm (T6.tower.terminalBoundary s).chart (r₆.surface.outgoingBoundary o_s.1).chart := by
    have hs_eq : s = dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := by
      rw [← hσ, dec.terminalToSigma.symm_apply_apply]
    rw [hs_eq, dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  have htb_supp_s : (T6.tower.terminalBoundary s).support = (r₆.surface.outgoingBoundary o_s.1).support :=
    htb_germ_s.framedCircle_image_eq
  let G_r6 := p1bStep3_outletDisk_retag_germ htb_germ_s G
  have hrot_s : r₆.surface.outletRotation o_s.1 = 1 := r₆.freeFactorUntwisted o_s.1 o_s.2
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    rintro (_ | _) h
    · cases h with | inl h1 => cases h1 | inr h2 => exact h2
    · rfl
  -- 9-piece compact decomposition of `T6.tower.support`
  let S_sib1 : Set complexTwoSpace := ⋃ j : r₁.Outlet, if j ≠ i₁ then (dec.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : r₂.Outlet, if j ≠ i₂ then (dec.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := r₁.surface.image ∪ S_sib1 ∪ r₂.surface.image ∪ S_sib2
  let S_sib3 : Set complexTwoSpace := ⋃ j : r₃.Outlet, if j ≠ i₃ then (dec.h₃ i₁ i₂ j).support else ∅
  let S_sib4 : Set complexTwoSpace := ⋃ j : r₄.Outlet, if j ≠ i₄ then (dec.h₄ i₁ i₂ i₃ j).support else ∅
  let S_sib5 : Set complexTwoSpace := ⋃ j : r₅.Outlet, if j ≠ i₅ then (dec.h₅ i₁ i₂ i₃ i₄ j).support else ∅
  let S_caps6 : Set complexTwoSpace := ⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image
  have hS_h5_eq : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support = r₆.surface.image ∪ S_caps6 := by
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact p1bStep3_stage6_support_eq ha₆ (dec.leaf₆ i₁ i₂ i₃ i₄ i₅)
  have hT_split : T6.tower.support =
      S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6 := by
    have h1 : T6.tower.support = r₁.surface.image ∪ S_sib1 ∪ (dec.h₁ i₁).support :=
      congrArg Tower.support dec.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (dec.h₁ i₁).support = r₂.surface.image ∪ S_sib2 ∪ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (dec.h₂ i₁ i₂).support = r₃.surface.image ∪ S_sib3 ∪ (dec.h₃ i₁ i₂ i₃).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ p1bStep3_uncapped_support_split i₃
    have h4 : (dec.h₃ i₁ i₂ i₃).support = r₄.surface.image ∪ S_sib4 ∪ (dec.h₄ i₁ i₂ i₃ i₄).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ p1bStep3_uncapped_support_split i₄
    have h5 : (dec.h₄ i₁ i₂ i₃ i₄).support = r₅.surface.image ∪ S_sib5 ∪ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ p1bStep3_uncapped_support_split i₅
    rw [h1, h2, h3, h4, h5, hS_h5_eq]; simp only [S_out3, union_assoc]
  have hS_out3_sub : S_out3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have hS_sib3_sub : S_sib3 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  have hS_sib4_sub : S_sib4 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  have hS_sib5_sub : S_sib5 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  have hS_caps6_sub : S_caps6 ⊆ T6.tower.support := by
    rw [hT_split]; intro x hx; exact Or.inr hx
  have hS_out3_cpt : IsCompact S_out3 :=
    ((r₁.surface.isCompact_image.union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₁ j).compact_support; exact isCompact_empty)).union
      r₂.surface.isCompact_image).union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₂ i₁ j).compact_support; exact isCompact_empty)
  have hS_sib3_cpt : IsCompact S_sib3 :=
    isCompact_iUnion fun j => by split_ifs; exact (dec.h₃ i₁ i₂ j).compact_support; exact isCompact_empty
  have hS_sib4_cpt : IsCompact S_sib4 :=
    isCompact_iUnion fun j => by split_ifs; exact (dec.h₄ i₁ i₂ i₃ j).compact_support; exact isCompact_empty
  have hS_sib5_cpt : IsCompact S_sib5 :=
    isCompact_iUnion fun j => by split_ifs; exact (dec.h₅ i₁ i₂ i₃ i₄ j).compact_support; exact isCompact_empty
  have hS_caps6_cpt : IsCompact S_caps6 :=
    r₆.surface.sites.finite.isCompact_biUnion fun p _ => (r₆.cap p).isCompact_image
  have hT_cont : ContinuousOn T6.Φ T6.tower.support := T6.smooth.continuousOn.mono hT_sub_W
  let K_colL : Set M := range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cl : IsClosed K_colL :=
    ((isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))).isClosed
  have hKcolL_disj_h1 : Disjoint K_colL (T6.Φ '' (dec.h₁ i₁).support) := hCol_l i₁
  -- Interior containment and layer disjointness
  have hR6_int_sub_h5 : r₆.surface.interiorImage ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR5_int_sub_h4 : r₅.surface.interiorImage ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR4_int_sub_h3 : r₄.surface.interiorImage ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hR3_int_sub_h2 : r₃.surface.interiorImage ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
  have hh5_int_h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ ((dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (ha₅.inside i₅))
  have hh4_int_h3 : (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ ((dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (ha₄.inside i₄))
  have hh3_int_h2 : (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ ((dec.h₃ i₁ i₂ i₃).nostrict.trans (ha₃.inside i₃))
  have hh2_int_h1 : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
  have hSout3_disj_h2 : Disjoint S_out3 (dec.h₂ i₁ i₂).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨⟨(ha₁.interior_disjoint i₁).symm.mono r₁.body hh2_int_h1, ?_⟩,
      (ha₂.interior_disjoint i₂).symm.mono_left r₂.body⟩, ?_⟩
    · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) (hh2_int_h1 hx2) hj
      · exact hj
    · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with hji
      · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hx2 hj
      · exact hj
  have hS3_disj_h3 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3) (dec.h₃ i₁ i₂ i₃).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hSout3_disj_h2.mono_right hh3_int_h2, (ha₃.interior_disjoint i₃).symm.mono_left r₃.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx3; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₃.sibling_interior_disjoint hji.symm) hx3 hj
    · exact hj
  have hS4_disj_h4 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4)
      (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS3_disj_h3.mono_right hh4_int_h3, (ha₄.interior_disjoint i₄).symm.mono_left r₄.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx4; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₄.sibling_interior_disjoint hji.symm) hx4 hj
    · exact hj
  have hS5_disj_h5 : Disjoint (S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪
        r₅.surface.image ∪ S_sib5) (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hS4_disj_h4.mono_right hh5_int_h4, (ha₅.interior_disjoint i₅).symm.mono_left r₅.body⟩, ?_⟩
    rw [disjoint_left]; intro x hx hx5; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    split_ifs at hj with hji
    · exact disjoint_left.mp (ha₅.sibling_interior_disjoint hji.symm) hx5 hj
    · exact hj
  have hScaps6_disj_r6Reg : Disjoint S_caps6 (r₆.surface.parametrization '' r₆.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hcap ⟨x, hx_reg, rfl⟩
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap
    have hct : r₆.surface.parametrization x ∈ (r₆.cap p).attachingBoundary.support :=
      r₆.contact rfl hp ▸ ⟨mem_image_of_mem _ hx_reg.1.1, hzp⟩
    rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
      (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₆.surface.parametrization x =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle p .first v) := by
      rw [← hv, r₆.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl
    have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles hp .first v)).1 hax
    exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles hp .first v)
  have hHigher5_disj_r5Reg : Disjoint (S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₅.surface.parametrization '' r₅.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₅.Outlet, r₅.surface.parametrization x ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).support := by
      rcases hh with (hs5 | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji; exact ⟨j, hj⟩; exact hj.elim
      · exact ⟨i₅, hR6_sub_h5 hr6⟩
      · exact ⟨i₅, hS_h5_eq.symm ▸ Or.inr hc6⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₅.surface.parametrization x ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
      ha₅.contact j ▸ ⟨r₅.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₅.entry j).framedCircle_image_eq, (r₅.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₅.surface.parametrization x =
        r₅.surface.parametrization (r₅.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₅.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₅.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₅.surface.sites.axisCircles_subset_interior (r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₅.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  have hHigher4_disj_r4Reg : Disjoint (S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6)
      (r₄.surface.parametrization '' r₄.surface.sites.regularInterior) := by
    rw [disjoint_left]; rintro _ hh ⟨x, hx_reg, rfl⟩
    have hmem_kid : ∃ j : r₄.Outlet, r₄.surface.parametrization x ∈ (dec.h₄ i₁ i₂ i₃ j).support := by
      rcases hh with (((hs4 | hr5) | hs5) | hr6) | hc6
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs4
        split_ifs at hj with hji; exact ⟨j, hj⟩; exact hj.elim
      · exact ⟨i₄, hR5_sub_h4 hr5⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hs5
        split_ifs at hj with hji
        · exact ⟨i₄, congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ j hj⟩
        · exact hj.elim
      · exact ⟨i₄, hsub_h5 (hR6_sub_h5 hr6)⟩
      · exact ⟨i₄, hsub_h5 (hS_h5_eq.symm ▸ Or.inr hc6)⟩
    obtain ⟨j, hj⟩ := hmem_kid
    have hct : r₄.surface.parametrization x ∈ (dec.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
      ha₄.contact j ▸ ⟨r₄.body (mem_image_of_mem _ hx_reg.1.1), hj⟩
    rw [(ha₄.entry j).framedCircle_image_eq, (r₄.outletCircle j).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₄.surface.parametrization x =
        r₄.surface.parametrization (r₄.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
      rw [← hv, TowerStage.outletCircle, r₄.surface.circle_outgoingBoundary j.1]; rfl
    have hxx := r₄.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₄.surface.sites.axisCircles_subset_interior (r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₄.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  -- `G` disjointness from `K_colL`, `r₆.regularInterior`, `r₃ ∪ r₄ ∪ r₅`
  have hG_bdy_eq : G.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} =
      T6.Φ '' (T6.tower.terminalBoundary s).support := p1bStep3_outletDisk_core_bdy_eq G
  have hKcolL_disj_G : Disjoint K_colL (range G.disc.disc.core) := by
    rw [disjoint_left]; rintro _ hK ⟨u, rfl⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hK_base : K_colL ⊆ T6.baseCarrier :=
        union_subset subset_union_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inr hz, rfl⟩)
      exact hG_open_own u.1 hu (hcore ▸ hK_base hK)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : G.disc.disc.core u ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support := by
        rw [← htb_supp_s, ← hG_bdy_eq]; exact ⟨u, hu1, rfl⟩
      have hsub_h1' : (r₆.surface.outgoingBoundary o_s.1).support ⊆ (dec.h₁ i₁).support :=
        (((r₆.surface.outgoingBoundary_subset_interior o_s.1).trans sdiff_subset).trans hR6_sub_h5).trans
          (((hsub_h5.trans hsub_h4).trans hsub_h3).trans hsub_h2)
      exact disjoint_left.mp hKcolL_disj_h1 hK (image_mono hsub_h1' hmem)
  have hG_disj_r6Reg : Disjoint (range G.disc.disc.core)
      (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨_, Or.inl (hR6_T (mem_image_of_mem _ hx_reg.1.1)), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : T6.Φ (r₆.surface.parametrization x) ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support := by
        rw [← htb_supp_s, ← hG_bdy_eq]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨z, hz, hzEq⟩ := hmem
      have hz_T : z ∈ T6.tower.support := hR6_T ((r₆.surface.outgoingBoundary_subset_interior o_s.1 hz).1)
      have hzx := T6.injective (hT_sub_W hz_T) (hR6_W (mem_image_of_mem _ hx_reg.1.1)) hzEq
      rw [hzx, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle] at hz
      obtain ⟨v, hv⟩ := hz
      rw [r₆.surface.circle_outgoingBoundary o_s.1] at hv
      have hxx := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)).1 hv.symm
      exact hx_reg.2 (hxx ▸ r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 v)
  have hsBdy_disj_r345 : Disjoint (T6.tower.terminalBoundary s).support
      (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image) := by
    rw [htb_supp_s]
    have h_int5 : (r₆.surface.outgoingBoundary o_s.1).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
      (r₆.surface.outgoingBoundary_subset_interior o_s.1).trans hR6_int_sub_h5
    exact ((ha₅.interior_disjoint i₅).mono h_int5 r₅.body).union_right
      ((ha₄.interior_disjoint i₄).mono (h_int5.trans hh5_int_h4) r₄.body) |>.union_right
      ((ha₃.interior_disjoint i₃).mono ((h_int5.trans hh5_int_h4).trans hh4_int_h3) r₃.body)
  have hG_disj_r345 : Disjoint (range G.disc.disc.core)
      (T6.Φ '' (r₅.surface.image ∪ r₄.surface.image ∪ r₃.surface.image)) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hzT : z ∈ T6.tower.support := by
        rcases hz with (h5 | h4) | h3; exact hR5_T h5; exact hR4_T h4; exact hR3_T h3
      exact hG_open_own u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : T6.Φ z ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
        rw [← hG_bdy_eq]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hmem
      have hzT : z ∈ T6.tower.support := by
        rcases hz with (h5 | h4) | h3; exact hR5_T h5; exact hR4_T h4; exact hR3_T h3
      have hwz := T6.injective (hT_sub_W (T6.tower.outlet_subset s hw)) (hT_sub_W hzT) hwEq
      exact Set.disjoint_left.mp hsBdy_disj_r345 (hwz ▸ hw) hz
  -- Initial disjointness of `C` from `r₆`, `r₅`, `r₄` (from `hC_disj_base_sdiff` + `hGood_r3`)!
  have hr456_disj_r3Reg : ∀ z, (z ∈ r₆.surface.image ∨ z ∈ r₅.surface.image ∨ z ∈ r₄.surface.image) →
      z ∉ r₃.surface.parametrization '' r₃.surface.sites.regularInterior := by
    intro z hz ⟨x, hx_reg, hxEq⟩
    have hz_h3 : z ∈ (dec.h₃ i₁ i₂ i₃).support := by
      rcases hz with h6 | h5 | h4
      · exact hsub_h4 (hsub_h5 (hR6_sub_h5 h6))
      · exact hsub_h4 (hR5_sub_h4 h5)
      · exact hR4_sub_h3 h4
    have hct : z ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
      ha₃.contact i₃ ▸ ⟨r₃.body (hxEq ▸ mem_image_of_mem _ hx_reg.1.1), hz_h3⟩
    rw [(ha₃.entry i₃).framedCircle_image_eq, (r₃.outletCircle i₃).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    have hax : r₃.surface.parametrization x =
        r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 v) := by
      rw [hxEq, ← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary i₃.1]; rfl
    have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
      (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)).1 hax
    exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)
  have hC_disj_r654 : ∀ S_ch : Set complexTwoSpace,
      (∀ z ∈ S_ch, z ∈ r₆.surface.image ∨ z ∈ r₅.surface.image ∨ z ∈ r₄.surface.image) →
      Disjoint (range C.disc.core) (T6.Φ '' S_ch) := by
    intro S_ch hSub
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
    have hzT : z ∈ T6.tower.support := by
      rcases hSub z hz with h6 | h5 | h4; exact hR6_T h6; exact hR5_T h5; exact hR4_T h4
    by_cases hr3 : T6.Φ z ∈ T6.Φ '' r₃.surface.image
    · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hGood_r3.2 u (hEq ▸ hr3)
      have hzx := T6.injective (hT_sub_W hzT) (hR3_W (mem_image_of_mem _ hx_reg.1.1)) (hEq.trans hxEq.symm)
      exact hr456_disj_r3Reg z (hSub z hz) ⟨x, hx_reg, hzx.symm⟩
    · exact disjoint_left.mp hC_disj_base_sdiff ⟨u, rfl⟩ ⟨Or.inl ⟨z, Or.inl hzT, hEq⟩, hEq ▸ hr3⟩
  have hC_disj_r6 : Disjoint (range C.disc.core) (T6.Φ '' r₆.surface.image) :=
    hC_disj_r654 _ fun _ h => Or.inl h
  have hC_disj_r5 : Disjoint (range C.disc.core) (T6.Φ '' r₅.surface.image) :=
    hC_disj_r654 _ fun _ h => Or.inr (Or.inl h)
  have hC_disj_r4 : Disjoint (range C.disc.core) (T6.Φ '' r₄.surface.image) :=
    hC_disj_r654 _ fun _ h => Or.inr (Or.inr h)
  -- Include `X_r3 := range C.core ∩ T6.Φ '' r₃.surface.image` in `X_keep'` for Steps 1–3 so `hGood_r3` is untouched!
  let X_r3 : Set M := range C.disc.core ∩ T6.Φ '' r₃.surface.image
  have hXr3_fin : X_r3.Finite :=
    (hGood_r3.1.image C.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
  let X_keep1 : Set M := X_keep ∪ X_r3
  have hXk1_fin : X_keep1.Finite := hX_fin.union hXr3_fin
  have hXk1_disj_G : Disjoint X_keep1 (range G.disc.disc.core) :=
    hX_disj_G.union_left (hG_disj_r345.symm.mono (inter_subset_right.trans (image_mono subset_union_right)) Subset.rfl)
  have hXr3_disj_r654 : ∀ S_ch : Set complexTwoSpace,
      (∀ z ∈ S_ch, z ∈ r₆.surface.image ∨ z ∈ r₅.surface.image ∨ z ∈ r₄.surface.image) →
      Disjoint X_r3 (T6.Φ '' S_ch) := fun S_ch hSub =>
    (hC_disj_r654 S_ch hSub).mono_left inter_subset_left
  -- **Step 1 (`G → r₆`)**: `p1bStep3_clear_outletDisk_crossings_to_stage6` with `B_excl = ∅, K_pt = ∅`!
  let S_rest1 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ S_caps6
  have hSrest1_sub : S_rest1 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hR5_T) hS_sib5_sub) hS_caps6_sub
  have hSrest1_cpt : IsCompact S_rest1 :=
    ((((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union r₅.surface.isCompact_image).union
      hS_sib5_cpt).union hS_caps6_cpt
  let K_rest1 : Set M := T6.Φ '' S_rest1
  have hKrest1_cl : IsClosed K_rest1 := (hSrest1_cpt.image_of_continuousOn (hT_cont.mono hSrest1_sub)).isClosed
  let Z_1 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ K_colL ∪ K_rest1
  have hclZ1_eq : closure Z_1 = OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ K_colL ∪ K_rest1 := by
    dsimp only [Z_1]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      hKcolL_cl.closure_eq, hKrest1_cl.closure_eq]
  have hG_Krest1_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_rest1}.Finite := by
    let u1 : ClosedD2 := ⟨complexToEuc2CLE_A8 (1 : ℂ),
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, norm_one])⟩
    refine (finite_singleton u1).subset fun u hu => ?_
    rcases hu with ⟨z, hz, hEq⟩
    have hu1 : ‖(u : Euc2)‖ = 1 := by
      by_contra hne1
      have hlt : ‖(u : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      have hcore : G.disc.disc.core u = G.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (G.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own u.1 hlt (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
    let w : ℂ := complexToEuc2CLE_A8.symm u.1
    have hw1 : ‖w‖ = 1 := (complexToEuc2CLE_A8_symm_norm u.1).trans hu1
    have hw_att : (w, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hw1, rfl⟩
    have hcol := G_r6.collar.self_of_nhdsSet hw_att
    have h2 : complexTwoToEuc4CLE_A8 (w, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [w, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ ((r₆.surface.outgoingBoundary o_s.1).chart (w, 0)) =
      G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (w, 0)) at hcol
    rw [h2, G.disc.disc.extMap_eq] at hcol
    let wu : unitCircle := ⟨w, mem_unitCircleSet.mpr hw1⟩
    have hchart_eq : (r₆.surface.outgoingBoundary o_s.1).chart (w, 0) =
        r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      congrFun (r₆.surface.circle_outgoingBoundary o_s.1) wu
    have hz_eq : z = r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      T6.injective (hT_sub_W (hSrest1_sub hz))
        (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1))
        (hEq.trans (hcol.symm.trans (congrArg T6.Φ hchart_eq)))
    rcases hz with hrest5 | hcap6
    · exfalso
      exact disjoint_left.mp hS5_disj_h5 hrest5 (hz_eq ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
        mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu))))
    · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
      have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
        r₆.contact rfl hp ▸ ⟨hz_eq ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1, hzp⟩
      rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
        (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
          (r₆.surface.outgoingBoundary o_s.1).circle wu := by
        rw [hv, hz_eq, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
      obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
      rw [hFree_second o_s.2] at h2ov
      have hw_eq1 : w = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
      rw [mem_singleton_iff]; apply Subtype.ext
      change u.1 = complexToEuc2CLE_A8 (1 : ℂ)
      rw [← hw_eq1]; exact (complexToEuc2CLE_A8.apply_symm_apply u.1).symm
  have hGZ1_fin : {u : ClosedD2 | G_r6.disc.disc.core u ∈ closure Z_1}.Finite := by
    rw [hclZ1_eq]
    refine (hKprot_G_fin.union hG_Krest1_fin).subset fun u hu => ?_
    rcases hu with ((((hO | hK) | hOb) | hCol') | hR)
    · exact (disjoint_left.mp hG_obs (mem_range_self u) hO).elim
    · exact Or.inl hK
    · exact (disjoint_left.mp hObdy_disj hOb (Or.inr (mem_range_self u))).elim
    · exact (disjoint_left.mp hKcolL_disj_G hCol' (mem_range_self u)).elim
    · exact Or.inr hR
  let q_seam_s : M := T6.Φ (r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI))
  have hqSeam_s_in_sBdy : q_seam_s ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
    rw [htb_supp_s, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
    exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
  have hqSeam_s_in_G : q_seam_s ∈ range G.disc.disc.core := by
    have hmem := hqSeam_s_in_sBdy; rw [← hG_bdy_eq] at hmem
    rcases hmem with ⟨u, _, hEq⟩; exact ⟨u, hEq⟩
  have hqSeam_s_nclZ1 : q_seam_s ∉ closure Z_1 := by
    rw [hclZ1_eq]
    have hq_W : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1)
    rintro ((((hO | hK) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_sBdy hK hqSeam_s_in_sBdy
    · exact disjoint_left.mp hObdy_disj hOb (Or.inr hqSeam_s_in_G)
    · exact disjoint_left.mp hKcolL_disj_G hCol' hqSeam_s_in_G
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest1_sub hz)) hq_W hEq
      rcases hz with hrest5 | hcap6
      · exact disjoint_left.mp hS5_disj_h5 hrest5 (hzz ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸
          mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI))))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcap6
        have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
          r₆.contact rfl hp ▸ ⟨hzz ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
            (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, hzp⟩
        rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
          (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
        obtain ⟨v, hv⟩ := hct
        have hEq_ov : (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
            (r₆.surface.outgoingBoundary o_s.1).circle p1bStep2_unitI := by
          rw [hv, hzz, r₆.surface.circle_outgoingBoundary o_s.1]; rfl
        obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap hEq_ov
        rw [hFree_second o_s.2] at h2ov
        have hI1 : (p1bStep2_unitI : ℂ) = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
        have him := congrArg Complex.im hI1
        norm_num [p1bStep2_unitI] at him
  have hqSeam_s_nC : q_seam_s ∉ range C.disc.core := fun hC =>
    disjoint_left.mp hC_disj_r6 hC ⟨_, mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
      (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, rfl⟩
  have hqSeam_s_nX1 : q_seam_s ∉ X_keep1 := fun hX =>
    disjoint_left.mp hXk1_disj_G hX hqSeam_s_in_G
  have hCG_nclZ1 : Disjoint (range C.disc.core ∩ range G_r6.disc.disc.core) (closure Z_1) := by
    rw [hclZ1_eq, disjoint_left]; rintro _ ⟨⟨u, rfl⟩, ⟨y, hyEq⟩⟩ ((((hO | hK) | hOb) | hCol') | hR)
    · exact disjoint_left.mp hG_obs ⟨y, hyEq⟩ hO
    · exact disjoint_left.mp hCG_disj_Kprot ⟨⟨u, rfl⟩, ⟨y, hyEq⟩⟩ hK
    · exact disjoint_left.mp hObdy_disj hOb (Or.inr ⟨y, hyEq⟩)
    · exact disjoint_left.mp hKcolL_disj_G hCol' ⟨y, hyEq⟩
    · rcases hR with ⟨z, hz, hzEq⟩
      have hy_lt : ‖y.1‖ < 1 := (hCG_transv u y hyEq.symm).2.1
      have hcore : G.disc.disc.core y = G.disc.disc.extMap (euc2ProdToEuc4 (y.1, 0)) :=
        (G.disc.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own y.1 hy_lt (hcore ▸ hyEq ▸ hzEq ▸ Or.inl ⟨z, Or.inl (hSrest1_sub hz), rfl⟩)
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hXk1_OX1, hΦ₁_out, hΦ₁_Z1, hΦ₁_OX1,
      hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hC1_disj_G, hGood_r6_sdiff⟩ :=
    p1bStep3_clear_outletDisk_crossings_to_stage6 P.orient C r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR6_W o_s.1 hrot_s G_r6 hG_fin
      (fun u hu hR6 => hG_open_own u hu (by rcases hR6 with ⟨z, hz, hEq⟩; exact hEq ▸ Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩))
      (empty_subset _) (disjoint_empty _) hΩs_open hG_Ωs hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      hGZ1_fin hqSeam_s_nclZ1 hqSeam_s_nC hqSeam_s_nX1 hXk1_fin hXk1_disj_G
      hCG_fin hCG_transv hCG_simple_C hCG_simple_G hCG_nclZ1
      (by simpa [sdiff_empty] using hC_disj_r6) hGen
  have hGood_r6 : P1BStep2GoodSurfaceHits P.orient C₁ r₆.surface T6.Φ :=
    close3A_goodHits_of_sdiff_empty C₁ r₆.surface T6.Φ hGood_r6_sdiff
  have hΦ₁_r3 : ∀ x ∈ T6.Φ '' r₃.surface.image, Φ₁ x = x := fun x hx =>
    hΦ₁_Z1 x (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))))) hx))
  obtain ⟨_, hC1_r3_eq, hGood_r3_1⟩ :=
    close3A_goodHits_preserved_by_diffeo Φ₁ r₃.surface T6.Φ hCo₁_pt hΦ₁_r3 hOX1_o
      (subset_union_right.trans hXk1_OX1) hΦ₁_OX1 hGood_r3
  have hC1_disj_r5 : Disjoint (range C₁.disc.core) (T6.Φ '' r₅.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hR5
    have hfix := hΦ₁_Z1 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inr hz))) hR5))
    exact disjoint_left.mp hC_disj_r5 hyC (Φ₁.injective hfix.symm ▸ hR5)
  have hC1_disj_r4 : Disjoint (range C₁.disc.core) (T6.Φ '' r₄.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hR4
    have hfix := hΦ₁_Z1 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))) hR4))
    exact disjoint_left.mp hC_disj_r4 hyC (Φ₁.injective hfix.symm ▸ hR4)
  -- **Step 2 (`r₆ → r₅`)**: `p1bStep2_clear_childSurface_to_parent`
  let S_rest2 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ r₄.surface.image ∪ S_sib4 ∪ S_sib5 ∪ S_caps6
  have hSrest2_sub : S_rest2 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hR4_T) hS_sib4_sub) hS_sib5_sub) hS_caps6_sub
  have hSrest2_cpt : IsCompact S_rest2 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      r₄.surface.isCompact_image).union hS_sib4_cpt).union hS_sib5_cpt).union hS_caps6_cpt
  let K_rest2 : Set M := T6.Φ '' S_rest2
  have hKrest2_cl : IsClosed K_rest2 := (hSrest2_cpt.image_of_continuousOn (hT_cont.mono hSrest2_sub)).isClosed
  let Z_2 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2
  have hclZ2_eq : closure Z_2 =
      OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest2 := by
    dsimp only [Z_2]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest2_cl.closure_eq]
  have hZ2_disj_r6Reg : Disjoint (closure Z_2)
      (T6.Φ '' (r₆.surface.parametrization '' r₆.surface.sites.regularInterior)) := by
    rw [hclZ2_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₆.surface.parametrization x ∈ r₆.surface.image := mem_image_of_mem _ hx.1.1
    rcases hy with ((((hO | hK) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR6_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r6Reg hK ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR6_T hx_img), rfl⟩))
    · exact disjoint_left.mp hG_disj_r6Reg hG ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (((hR6_sub_h5 hx_img |> hsub_h5) |> hsub_h4) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest2_sub hz)) (hR6_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inl (Or.inr h3))))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inl (Or.inl (Or.inr h4)))
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS5_disj_h5 (Or.inr h5)
          (hzx ▸ hR6_int_sub_h5 (r₆.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hScaps6_disj_r6Reg h6 (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r6 : M := T6.Φ (r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI))
  have hqSeam_r6_nclZ2 : q_seam_r6 ∉ closure Z_2 := by
    rw [hclZ2_eq]
    have hq_r5 := r₅.surface.sites.axisCircles_subset_interior
      (r₅.surface.sites.generatingCircle_axisCircles i₅.1.1.2 i₅.1.2 p1bStep2_unitI)
    have hq_W : r₅.surface.parametrization (r₅.surface.sites.generatingCircle i₅.1.1.1 i₅.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR5_W (mem_image_of_mem _ hq_r5.1)
    rintro (((((hO | hK) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inl (mem_image_of_mem _ hq_r5.1))))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR5_T (mem_image_of_mem _ hq_r5.1)), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inl (mem_image_of_mem _ hq_r5.1))))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR5_sub_h4 (mem_image_of_mem _ hq_r5.1) |> hsub_h4) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest2_sub hz)) hq_W hEq
      rcases hz with (h4rest | hsib5) | hcaps6
      · exact disjoint_left.mp hS4_disj_h4 h4rest
          (hzz ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r5))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hsib5
        split_ifs at hj with hji
        · have hct : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support :=
            ha₅.contact j ▸ ⟨r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1), hj⟩
          rw [(ha₅.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₅.surface
            (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hcaps6
        have h3 : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
        exact disjoint_left.mp (ha₅.interior_disjoint i₅) h3 (r₅.body (hzz ▸ mem_image_of_mem _ hq_r5.1))
  obtain ⟨Φ₂, C₂, O_X2, _, hOX2_o, hXk2_OX2, hΦ₂_out, hΦ₂_Z2, hΦ₂_OX2,
      hFr₂, _, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgerm₂, hC2_disj_r6, hGood_r5, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C₁ r₅.surface r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR5_W hR6_W hR56_inter i₅.1 hR56_germ
      hΩW_open hR6_ΩW hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hZ2_disj_r6Reg hqSeam_r6_nclZ2 hXk1_fin
      ((hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩)).union_left
        (hXr3_disj_r654 _ fun _ h => Or.inl h))
      hGen₁ hGood_r6 (close3A_goodHits_of_disjoint C₁ r₅.surface T6.Φ hC1_disj_r5)
  have hΦ₂_r3 : ∀ x ∈ T6.Φ '' r₃.surface.image, Φ₂ x = x := fun x hx =>
    hΦ₂_Z2 x (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))) hx))
  obtain ⟨_, hC2_r3_eq, hGood_r3_2⟩ :=
    close3A_goodHits_preserved_by_diffeo Φ₂ r₃.surface T6.Φ hCo₂_pt hΦ₂_r3 hOX2_o
      (by rw [hC1_r3_eq]; exact subset_union_right.trans (subset_union_left.trans hXk2_OX2)) hΦ₂_OX2 hGood_r3_1
  have hC2_disj_G : Disjoint (range C₂.disc.core) (range G.disc.disc.core) := by
    rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC1, rfl⟩ hG
    have hfix := hΦ₂_Z2 _ (Or.inl (Or.inl (Or.inr hG)))
    exact disjoint_left.mp hC1_disj_G hyC1 (Φ₂.injective hfix.symm ▸ hG)
  have hC2_disj_r4 : Disjoint (range C₂.disc.core) (T6.Φ '' r₄.surface.image) := by
    rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC1, rfl⟩ hR4
    have hfix := hΦ₂_Z2 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))) hR4))
    exact disjoint_left.mp hC1_disj_r4 hyC1 (Φ₂.injective hfix.symm ▸ hR4)
  -- **Step 3 (`r₅ → r₄`)**: `p1bStep2_clear_childSurface_to_parent`
  let S_rest3 : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.image ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest3_sub : S_rest3 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hR3_T) hS_sib3_sub) hS_sib4_sub) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest3_cpt : IsCompact S_rest3 :=
    (((((hS_out3_cpt.union r₃.surface.isCompact_image).union hS_sib3_cpt).union
      hS_sib4_cpt).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest3 : Set M := T6.Φ '' S_rest3
  have hKrest3_cl : IsClosed K_rest3 := (hSrest3_cpt.image_of_continuousOn (hT_cont.mono hSrest3_sub)).isClosed
  let Z_3 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3
  have hclZ3_eq : closure Z_3 =
      OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest3 := by
    dsimp only [Z_3]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest3_cl.closure_eq]
  have hZ3_disj_r5Reg : Disjoint (closure Z_3)
      (T6.Φ '' (r₅.surface.parametrization '' r₅.surface.sites.regularInterior)) := by
    rw [hclZ3_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₅.surface.parametrization x ∈ r₅.surface.image := mem_image_of_mem _ hx.1.1
    rcases hy with ((((hO | hK) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR5_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inl hx_img)))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR5_T hx_img), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inl hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, ((hR5_sub_h4 hx_img |> hsub_h4) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest3_sub hz)) (hR5_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inl (Or.inr h1))))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inl (Or.inl (Or.inr h2)))
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS4_disj_h4 (Or.inr h3)
          (hzx ▸ hR5_int_sub_h4 (r₅.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inl h4)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher5_disj_r5Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r5 : M := T6.Φ (r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI))
  have hqSeam_r5_nclZ3 : q_seam_r5 ∉ closure Z_3 := by
    rw [hclZ3_eq]
    have hq_r4 := r₄.surface.sites.axisCircles_subset_interior
      (r₄.surface.sites.generatingCircle_axisCircles i₄.1.1.2 i₄.1.2 p1bStep2_unitI)
    have hq_W : r₄.surface.parametrization (r₄.surface.sites.generatingCircle i₄.1.1.1 i₄.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR4_W (mem_image_of_mem _ hq_r4.1)
    rintro (((((hO | hK) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1))))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR4_T (mem_image_of_mem _ hq_r4.1)), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inr (mem_image_of_mem _ hq_r4.1))))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol'
        ⟨_, (hR4_sub_h3 (mem_image_of_mem _ hq_r4.1) |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest3_sub hz)) hq_W hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inl h0))
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inr h1))
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inr h2)
          (hzz ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r4))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h3
        split_ifs at hj with hji
        · have hct : z ∈ (dec.h₄ i₁ i₂ i₃ j).attachingBoundary.support :=
            ha₄.contact j ▸ ⟨r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1), hj⟩
          rw [(ha₄.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₄.surface
            (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h4
        split_ifs at hj with hji
        · have hz_h4 : z ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
            by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support
            · rw [(ha₅.entry j).framedCircle_image_eq] at hbd
              exact hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior j.1 hbd)
            · exact (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸
                ((dec.h₅ i₁ i₂ i₃ i₄ j).nostrict.trans (ha₅.inside j))) ⟨hj, hbd⟩
          exact disjoint_left.mp (ha₄.interior_disjoint i₄) hz_h4 (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
        · exact hj
      · have hz_int5 : z ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
          by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).attachingBoundary.support
          · rw [(ha₅.entry i₅).framedCircle_image_eq] at hbd
            exact hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior i₅.1 hbd)
          · exact hh5_int_h4 ⟨hR6_sub_h5 h5, hbd⟩
        exact disjoint_left.mp (ha₄.interior_disjoint i₄) hz_int5 (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp h6
        have h3 : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
        exact disjoint_left.mp (ha₄.interior_disjoint i₄) (hh5_int_h4 h3) (r₄.body (hzz ▸ mem_image_of_mem _ hq_r4.1))
  obtain ⟨Φ₃, C₃, O_X3, _, hOX3_o, hXk3_OX3, hΦ₃_out, hΦ₃_Z3, hΦ₃_OX3,
      hFr₃, _, hCo₃, hCo₃_pt, hGen₃, hsi₃, hgerm₃, hC3_disj_r5, hGood_r4, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C₂ r₄.surface r₅.surface
      T6.openW T6.smooth T6.injective T6.regular hR4_W hR5_W hR45_inter i₄.1 hR45_germ
      hΩW_open hR5_ΩW hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hZ3_disj_r5Reg hqSeam_r5_nclZ3 hXk1_fin
      ((hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR5_T hz), rfl⟩)).union_left
        (hXr3_disj_r654 _ fun _ h => Or.inr (Or.inl h)))
      hGen₂ hGood_r5 (close3A_goodHits_of_disjoint C₂ r₄.surface T6.Φ hC2_disj_r4)
  have hΦ₃_r3 : ∀ x ∈ T6.Φ '' r₃.surface.image, Φ₃ x = x := fun x hx =>
    hΦ₃_Z3 x (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz)))))) hx))
  obtain ⟨_, _, hGood_r3_3⟩ :=
    close3A_goodHits_preserved_by_diffeo Φ₃ r₃.surface T6.Φ hCo₃_pt hΦ₃_r3 hOX3_o
      (by rw [hC2_r3_eq, hC1_r3_eq]; exact subset_union_right.trans (subset_union_left.trans hXk3_OX3)) hΦ₃_OX3 hGood_r3_2
  have hC3_disj_G : Disjoint (range C₃.disc.core) (range G.disc.disc.core) := by
    rw [hCo₃, disjoint_left]; rintro _ ⟨y, hyC2, rfl⟩ hG
    have hfix := hΦ₃_Z3 _ (Or.inl (Or.inl (Or.inr hG)))
    exact disjoint_left.mp hC2_disj_G hyC2 (Φ₃.injective hfix.symm ▸ hG)
  have hC3_disj_r6 : Disjoint (range C₃.disc.core) (T6.Φ '' r₆.surface.image) := by
    rw [hCo₃, disjoint_left]; rintro _ ⟨y, hyC2, rfl⟩ hR6
    have hfix := hΦ₃_Z3 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6))
    exact disjoint_left.mp hC2_disj_r6 hyC2 (Φ₃.injective hfix.symm ▸ hR6)
  -- **Step 4 (`r₄ → r₃`)**: `p1bStep2_clear_childSurface_to_parent` preserving existing `hGood_r3_3`!
  let S_rest4 : Set complexTwoSpace :=
    S_out3 ∪ S_sib3 ∪ S_sib4 ∪ r₅.surface.image ∪ S_sib5 ∪ r₆.surface.image ∪ S_caps6
  have hSrest4_sub : S_rest4 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
      hS_out3_sub hS_sib3_sub) hS_sib4_sub) hR5_T) hS_sib5_sub) hR6_T) hS_caps6_sub
  have hSrest4_cpt : IsCompact S_rest4 :=
    (((((hS_out3_cpt.union hS_sib3_cpt).union hS_sib4_cpt).union
      r₅.surface.isCompact_image).union hS_sib5_cpt).union r₆.surface.isCompact_image).union hS_caps6_cpt
  let K_rest4 : Set M := T6.Φ '' S_rest4
  have hKrest4_cl : IsClosed K_rest4 := (hSrest4_cpt.image_of_continuousOn (hT_cont.mono hSrest4_sub)).isClosed
  let Z_4 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4
  have hclZ4_eq : closure Z_4 =
      OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_colL ∪ K_rest4 := by
    dsimp only [Z_4]
    simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq,
      hKcolL_cl.closure_eq, hKrest4_cl.closure_eq]
  have hZ4_disj_r4Reg : Disjoint (closure Z_4)
      (T6.Φ '' (r₄.surface.parametrization '' r₄.surface.sites.regularInterior)) := by
    rw [hclZ4_eq, disjoint_left]; rintro y hy ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx_img : r₄.surface.parametrization x ∈ r₄.surface.image := mem_image_of_mem _ hx.1.1
    rcases hy with ((((hO | hK) | hOb) | hG) | hCol') | hR
    · exact disjoint_left.mp hW_disj_obs ⟨_, hR4_W hx_img, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inl (Or.inr hx_img)))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR4_T hx_img), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inl (Or.inr hx_img)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol' ⟨_, (hR4_sub_h3 hx_img |> hsub_h3) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzx := T6.injective (hT_sub_W (hSrest4_sub hz)) (hR4_W hx_img) hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hS3_disj_h3 (Or.inl (Or.inl h0))
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hS3_disj_h3 (Or.inr h1)
          (hzx ▸ hR4_int_sub_h3 (r₄.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx.1))
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inl h2)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inl (Or.inr h3)))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inl (Or.inr h4))) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inl (Or.inr h5)) (hzx ▸ ⟨x, hx, rfl⟩)
      · exact disjoint_left.mp hHigher4_disj_r4Reg (Or.inr h6) (hzx ▸ ⟨x, hx, rfl⟩)
  let q_seam_r4 : M := T6.Φ (r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI))
  have hqSeam_r4_nclZ4 : q_seam_r4 ∉ closure Z_4 := by
    rw [hclZ4_eq]
    have hq_r3 := r₃.surface.sites.axisCircles_subset_interior
      (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 p1bStep2_unitI)
    have hq_W : r₃.surface.parametrization (r₃.surface.sites.generatingCircle i₃.1.1.1 i₃.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR3_W (mem_image_of_mem _ hq_r3.1)
    rintro (((((hO | hK) | hOb) | hG) | hCol') | hR)
    · exact disjoint_left.mp hW_disj_obs ⟨_, hq_W, rfl⟩ hO
    · exact disjoint_left.mp hKprot_disj_r345 hK (mem_image_of_mem T6.Φ (Or.inr (mem_image_of_mem _ hq_r3.1)))
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hq_r3.1)), rfl⟩))
    · exact disjoint_left.mp hG_disj_r345 hG (mem_image_of_mem T6.Φ (Or.inr (mem_image_of_mem _ hq_r3.1)))
    · exact disjoint_left.mp hKcolL_disj_h1 hCol' ⟨_, hR3_sub_h2 (mem_image_of_mem _ hq_r3.1) |> hsub_h2, rfl⟩
    · rcases hR with ⟨z, hz, hEq⟩
      have hzz := T6.injective (hT_sub_W (hSrest4_sub hz)) hq_W hEq
      rcases hz with (((((h0 | h1) | h2) | h3) | h4) | h5) | h6
      · exact disjoint_left.mp hSout3_disj_h2 h0
          (hzz ▸ hR3_int_sub_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hq_r3))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h1
        split_ifs at hj with hji
        · have hct : z ∈ (dec.h₃ i₁ i₂ j).attachingBoundary.support :=
            ha₃.contact j ▸ ⟨r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1), hj⟩
          rw [(ha₃.entry j).framedCircle_image_eq] at hct
          exact p1bStep2_generatingCircle_I_not_mem_other_outlet r₃.surface
            (fun h => hji (Subtype.ext h.symm)) (hzz ▸ hct)
        · exact hj
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h2
        split_ifs at hj with hji
        · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
            by_cases hbd : z ∈ (dec.h₄ i₁ i₂ i₃ j).attachingBoundary.support
            · rw [(ha₄.entry j).framedCircle_image_eq] at hbd
              exact hR4_int_sub_h3 (r₄.surface.outgoingBoundary_subset_interior j.1 hbd)
            · exact (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸
                ((dec.h₄ i₁ i₂ i₃ j).nostrict.trans (ha₄.inside j))) ⟨hj, hbd⟩
          exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
          by_cases hbd : z ∈ (dec.h₄ i₁ i₂ i₃ i₄).attachingBoundary.support
          · rw [(ha₄.entry i₄).framedCircle_image_eq] at hbd
            exact hR4_int_sub_h3 (r₄.surface.outgoingBoundary_subset_interior i₄.1 hbd)
          · exact hh4_int_h3 ⟨hR5_sub_h4 h3, hbd⟩
        exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h4
        split_ifs at hj with hji
        · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
            by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ j).attachingBoundary.support
            · rw [(ha₅.entry j).framedCircle_image_eq] at hbd
              exact hh4_int_h3 (hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior j.1 hbd))
            · exact hh4_int_h3 ((congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸
                ((dec.h₅ i₁ i₂ i₃ i₄ j).nostrict.trans (ha₅.inside j))) ⟨hj, hbd⟩)
          exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
        · exact hj
      · have hz_int : z ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
          by_cases hbd : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).attachingBoundary.support
          · rw [(ha₅.entry i₅).framedCircle_image_eq] at hbd
            exact hh4_int_h3 (hR5_int_sub_h4 (r₅.surface.outgoingBoundary_subset_interior i₅.1 hbd))
          · exact hh4_int_h3 (hh5_int_h4 ⟨hR6_sub_h5 h5, hbd⟩)
        exact disjoint_left.mp (ha₃.interior_disjoint i₃) hz_int (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp h6
        have h3' : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
          congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
        exact disjoint_left.mp (ha₃.interior_disjoint i₃) (hh4_int_h3 (hh5_int_h4 h3')) (r₃.body (hzz ▸ mem_image_of_mem _ hq_r3.1))
  obtain ⟨Φ₄, C₄, O_X4, _, hOX4_o, hXk4_OX4, hΦ₄_out, hΦ₄_Z4, hΦ₄_OX4,
      hFr₄, _, hCo₄, hCo₄_pt, hGen₄, hsi₄, hgerm₄, hC4_disj_r4, hGood_r3_4, _, _, _, _⟩ :=
    p1bStep2_clear_childSurface_to_parent P.orient C₃ r₃.surface r₄.surface
      T6.openW T6.smooth T6.injective T6.regular hR3_W hR4_W hR34_inter i₃.1 hR34_germ
      hΩW_open hR4_ΩW hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hZ4_disj_r4Reg hqSeam_r4_nclZ4 hX_fin
      (hX_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR4_T hz), rfl⟩))
      hGen₃ hGood_r4 hGood_r3_3
  -- Compose `Φ := Φ₁.trans (Φ₂.trans (Φ₃.trans Φ₄))` and collect all invariants!
  let Φ : SmoothDiffeo4D M := Φ₁.trans (Φ₂.trans (Φ₃.trans Φ₄))
  let O_X : Set M := O_X1 ∩ O_X2 ∩ O_X3 ∩ O_X4
  have hOX_o : IsOpen O_X := ((hOX1_o.inter hOX2_o).inter hOX3_o).inter hOX4_o
  have hX_OX : X_keep ⊆ O_X := fun x hx =>
    ⟨⟨⟨hXk1_OX1 (Or.inl hx), hXk2_OX2 (Or.inl (Or.inl hx))⟩,
      hXk3_OX3 (Or.inl (Or.inl hx))⟩, hXk4_OX4 (Or.inl hx)⟩
  have hΦ_out : ∀ x ∉ Ω_sub1E ∪ Ω_W, Φ x = x := fun x hx => by
    have h1 : x ∉ Ω_sub1E := fun h => hx (Or.inl h)
    have h2 : x ∉ Ω_W := fun h => hx (Or.inr h)
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_out x h1, hΦ₂_out x h2, hΦ₃_out x h2, hΦ₄_out x h2]
  have hΦ_fix : ∀ x ∈ K_prot ∪ O_bdy ∪ OG.obstacleWExt, Φ x = x := fun x hx => by
    have h1 : Φ₁ x = x := hΦ₁_Z1 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inr hK)))
      · exact Or.inl (Or.inl (Or.inr hO))
      · exact Or.inl (Or.inl (Or.inl (Or.inl hE))))
    have h2 : Φ₂ x = x := hΦ₂_Z2 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hO)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))
    have h3 : Φ₃ x = x := hΦ₃_Z3 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hO)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))
    have h4 : Φ₄ x = x := hΦ₄_Z4 x (by
      rcases hx with (hK | hO) | hE
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hO)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hE)))))
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x; rw [h1, h2, h3, h4]
  have hΦ_OX : ∀ x ∈ O_X, Φ x = x := fun x ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => by
    change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x
    rw [hΦ₁_OX1 x h1, hΦ₂_OX2 x h2, hΦ₃_OX3 x h3, hΦ₄_OX4 x h4]
  have hFr_eq : range C₄.disc.framing = Φ '' range C.disc.framing := by
    rw [hFr₄, hFr₃, hFr₂, hFr₁, ← image_comp, ← image_comp, ← image_comp]; rfl
  have hFr_sub : range C₄.disc.framing ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W := by
    rw [hFr_eq]; rintro _ ⟨x, hx, rfl⟩
    by_cases hmem : x ∈ Ω_sub1E ∪ Ω_W
    · have hΦm : Φ x ∈ Ω_sub1E ∪ Ω_W := by
        by_contra hnot
        exact hnot ((Φ.injective (hΦ_out (Φ x) hnot)).symm ▸ hmem)
      rcases hΦm with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · rw [hΦ_out x hmem]; exact Or.inl (Or.inl hx)
  have hFr_open_sub : C₄.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ Ω_sub1E ∪ Ω_W := by
    rintro _ ⟨p, hp, rfl⟩
    have hmem : C₄.disc.framing p ∈ Φ '' range C.disc.framing := hFr_eq ▸ mem_range_self p
    rcases hmem with ⟨_, ⟨q, rfl⟩, hq⟩
    by_cases hqΩ : C.disc.framing q ∈ Ω_sub1E ∪ Ω_W
    · have hΦm : C₄.disc.framing p ∈ Ω_sub1E ∪ Ω_W := by
        by_contra hnot
        have h1 : C₄.disc.framing p = C.disc.framing q :=
          Φ.injective ((hΦ_out _ hnot).trans hq.symm)
        exact hnot (h1.symm ▸ hqΩ)
      rcases hΦm with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · have hfix' : C₄.disc.framing p = C.disc.framing q := hq.symm.trans (hΦ_out _ hqΩ)
      by_cases hqo : (q.1 : Euc2) ∈ OpenD2
      · rw [hfix']; exact Or.inl (Or.inl ⟨q, hqo, rfl⟩)
      · exfalso
        have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        have hb : C.disc.framing q ∈ range b.map :=
          ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩).symm⟩
        exact disjoint_left.mp C₄.open_disj_bdy ⟨p, hp, rfl⟩ (hfix'.symm ▸ hb)
  have hCo_eq : range C₄.disc.core = Φ '' range C.disc.core := by
    rw [hCo₄, hCo₃, hCo₂, hCo₁, ← image_comp, ← image_comp, ← image_comp]; rfl
  have hCo_pt : ∀ u : Euc2, discCoreMap4D C₄.disc u = Φ (discCoreMap4D C.disc u) := fun u => by
    rw [hCo₄_pt u, hCo₃_pt u, hCo₂_pt u, hCo₁_pt u]; rfl
  have hC4_disj_G : Disjoint (range C₄.disc.core) (range G.disc.disc.core) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC3, rfl⟩ hG
    have hfix := hΦ₄_Z4 _ (Or.inl (Or.inl (Or.inr hG)))
    exact disjoint_left.mp hC3_disj_G hyC3 (Φ₄.injective hfix.symm ▸ hG)
  have hC4_disj_r5 : Disjoint (range C₄.disc.core) (T6.Φ '' r₅.surface.image) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC3, rfl⟩ hR5
    have hfix := hΦ₄_Z4 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inl (Or.inl (Or.inr hz)))) hR5))
    exact disjoint_left.mp hC3_disj_r5 hyC3 (Φ₄.injective hfix.symm ▸ hR5)
  have hC4_disj_r6 : Disjoint (range C₄.disc.core) (T6.Φ '' r₆.surface.image) := by
    rw [hCo₄, disjoint_left]; rintro _ ⟨y, hyC3, rfl⟩ hR6
    have hfix := hΦ₄_Z4 _ (Or.inr (image_mono (fun z hz => Or.inl (Or.inr hz)) hR6))
    exact disjoint_left.mp hC3_disj_r6 hyC3 (Φ₄.injective hfix.symm ▸ hR6)
  have hC4_disj_base_sdiff : Disjoint (range C₄.disc.core) (T6.baseCarrier \ T6.Φ '' r₃.surface.image) := by
    rw [disjoint_left]; rintro y hyC4 ⟨hyB, hynR3⟩
    have hfix_all : ∀ x, (x ∈ K_colL ∨
        x ∈ T6.Φ '' (S_out3 ∪ S_sib3 ∪ S_sib4 ∪ S_sib5 ∪ S_caps6)) → Φ x = x := by
      intro x hx
      have h1 : Φ₁ x = x := hΦ₁_Z1 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      have h2 : Φ₂ x = x := hΦ₂_Z2 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      have h3 : Φ₃ x = x := hΦ₃_Z3 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h)
      have h4 : Φ₄ x = x := hΦ₄_Z4 x (by
        rcases hx with hC' | ⟨z, hz, rfl⟩
        · exact Or.inl (Or.inr hC')
        · refine Or.inr ⟨z, ?_, rfl⟩
          rcases hz with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h)
      change Φ₄ (Φ₃ (Φ₂ (Φ₁ x))) = x; rw [h1, h2, h3, h4]
    have hcontra_fixed : Φ y = y → False := fun hfy => by
      rw [hCo_eq] at hyC4
      obtain ⟨x, hxC, hxEq⟩ := hyC4
      have hxy : x = y := Φ.injective (hxEq.trans hfy.symm)
      exact disjoint_left.mp hC_disj_base_sdiff (hxy ▸ hxC) ⟨hyB, hynR3⟩
    rcases hyB with ⟨z, hzT | hzL, rfl⟩ | hcol
    · rw [hT_split] at hzT
      rcases hzT with (((((((h0 | h3) | hs3) | h4) | hs4) | h5) | hs5) | h6) | hc6
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inl (Or.inl (Or.inl h0))), rfl⟩))
      · exact hynR3 ⟨z, h3, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inl (Or.inl (Or.inr hs3))), rfl⟩))
      · exact disjoint_left.mp hC4_disj_r4 hyC4 ⟨z, h4, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inl (Or.inr hs4)), rfl⟩))
      · exact disjoint_left.mp hC4_disj_r5 hyC4 ⟨z, h5, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inl (Or.inr hs5), rfl⟩))
      · exact disjoint_left.mp hC4_disj_r6 hyC4 ⟨z, h6, rfl⟩
      · exact hcontra_fixed (hfix_all _ (Or.inr ⟨z, Or.inr hc6, rfl⟩))
    · exact hcontra_fixed (hfix_all _ (Or.inl (Or.inr ⟨z, hzL, rfl⟩)))
    · exact hcontra_fixed (hfix_all _ (Or.inl (Or.inl hcol)))
  exact ⟨Φ, C₄, O_X, hOX_o, hX_OX, hΦ_out, hΦ_fix, hΦ_OX, hFr_eq, hFr_sub, hFr_open_sub, hCo_eq, hCo_pt,
    hGen₄, hsi₄.trans (hsi₃.trans (hsi₂.trans hsi₁)), hgerm₄.trans (hgerm₃.trans (hgerm₂.trans hgerm₁)),
    hC4_disj_G, hC4_disj_base_sdiff, hGood_r3_4⟩

set_option maxHeartbeats 3200000 in
/-- **Per-Handle Batch Balanced Clearing (`close3A_clear_cap_off_handle_cap7Pos`)**:
Clears ANY generic `C : SmoothCap4D b` off ALL `m` Stage-7 `(+)`-caps `G : Fin m → SwarmLevel4OutletDisk`
attached under ONE Stage-2 handle `(i₁, i₂)` of `T6`, pushing all `m` caps down to `r₃ = dec.r₃ i₁ i₂`
without touching `closure U_A2`, and clearing ALL accumulated hits on `r₃` in ONE call to `hDS_r3` +
`close3A_slide_and_clear_surface_hits_reg`, preserving exact `b`, `P1BStep2GenericCap`, exact
`discSelfInterSignSum`, exact `𝓝ˢ attachingCircle` germ, and `K_keep ∪ T6.baseCarrier ∪ ⋃ j, range (G j).core`
disjointness! -/
theorem close3A_clear_cap_off_handle_cap7Pos
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol_l : ∀ i₁' : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁').support))
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {m : ℕ} (s : Fin m → T6.tower.Terminal)
    (hs_inj : Function.Injective s)
    (hs_handle : ∀ j : Fin m, (⟨(dec.terminalToSigma (s j)).1.1, (dec.terminalToSigma (s j)).1.2.1⟩ :
      Σ a₁ : dec.r₁.Outlet, (dec.r₂ a₁).Outlet) = ⟨i₁, i₂⟩)
    (G : ∀ j : Fin m, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary (s j)) T6.Φ (T6.D_o (s j)) (T6.U_mod (s j)))
    (hG_fin : ∀ j₁ j₂ : Fin m,
      {p : ClosedD2 × ClosedD2 | (j₁, p.1) ≠ (j₂, p.2) ∧
        (G j₁).disc.disc.core p.1 = (G j₂).disc.disc.core p.2}.Finite)
    (hG_open_own : ∀ j : Fin m, ∀ u : Euc2, ‖u‖ < 1 →
      (G j).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hC_disj_base : Disjoint (range C.disc.core) T6.baseCarrier)
    (hb_disj_base : Disjoint (range b.map) T6.baseCarrier)
    (hb_disj_G : ∀ j : Fin m, Disjoint (range b.map) (range (G j).disc.disc.core))
    {K_keep Ω_sub1E Ω_W U_A2 Ω_all : Set M}
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hb_disj_Kkeep : Disjoint (range b.map) K_keep)
    (hKkeep_G_fin : ∀ j : Fin m, {u : ClosedD2 | (G j).disc.disc.core u ∈ K_keep}.Finite)
    (hKkeep_disj_h2 : Disjoint K_keep (T6.Φ '' (dec.h₂ i₁ i₂).support))
    (hΩs_open : IsOpen Ω_sub1E)
    (hG_Ωs : ∀ j : Fin m, range (G j).disc.disc.core ⊆ Ω_sub1E)
    (hΩW_open : IsOpen Ω_W)
    (hΩW_h2 : T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ Ω_W)
    (_hUA2_open : IsOpen U_A2)
    (hUA2_cl_disj_base : Disjoint (closure U_A2) T6.baseCarrier)
    (hUA2_cl_disj_G : ∀ j : Fin m, Disjoint (closure U_A2) (range (G j).disc.disc.core))
    (hUA2_cl_disj_C : Disjoint (closure U_A2) (range C.disc.core))
    (hUA2_cl_disj_b : Disjoint (closure U_A2) (range b.map))
    (hUA2_disj_Kkeep : Disjoint U_A2 K_keep)
    (hΩall_open : IsOpen Ω_all)
    (hC_open_Ωall : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all)
    (hΩs_sub_Ωall : Ω_sub1E ⊆ Ω_all)
    (hΩW_sub_Ωall : Ω_W ⊆ Ω_all)
    (hUA2_sub_Ωall : U_A2 ⊆ Ω_all)
    (hDS_r3 : ∀ (K_avoid : Set M),
      IsClosed K_avoid →
      Disjoint K_avoid U_A2 →
      (K_avoid ∩ T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
        (dec.r₃ i₁ i₂).surface.sites.regularInterior)).Finite →
      ∀ N : ℕ,
        Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt
          (dec.r₃ i₁ i₂).surface T6.Φ (U_A2 ∪ Ω_W) K_avoid N)) :
    ∃ C_out : SmoothCap4D b,
      C_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
      range C_out.disc.core ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W ∪ U_A2 ∧
      P1BStep2GenericCap P.orient C_out ∧
      discSelfInterSignSum P.orient C_out.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ j : Fin m, Disjoint (range C_out.disc.core) (range (G j).disc.disc.core)) ∧
      Disjoint (range C_out.disc.core) T6.baseCarrier ∧
      Disjoint (range C_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  let r₁ := dec.r₁
  let r₂ := dec.r₂ i₁
  let r₃ := dec.r₃ i₁ i₂
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hsub_h1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hsub_h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support := congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ r₃.body.trans (Tower.stage _)
  have hR3_T : r₃.surface.image ⊆ T6.tower.support := (hR3_sub_h2.trans hsub_h2).trans hsub_h1
  have hR3_W : r₃.surface.image ⊆ T6.W := hR3_T.trans hT_sub_W
  have hR3_ΩW : T6.Φ '' r₃.surface.image ⊆ Ω_W := (image_mono hR3_sub_h2).trans hΩW_h2
  have hBase_cpt : IsCompact T6.baseCarrier := p1bStep3_t6_baseCarrier_isCompact T6
  have hGall_cpt : IsCompact (⋃ j : Fin m, range (G j).disc.disc.core) :=
    isCompact_iUnion fun j => isCompact_range (G j).disc.disc.core.continuous
  -- Open neighborhood `O_bdy ⊇ range b.map` with `closure O_bdy` disjoint from `T6.baseCarrier ∪ ⋃ j, range (G j).core`!
  obtain ⟨O_bdy, hObdy_o, hObdy_bdy, hObdy_disj⟩ :=
    close3A_exists_open_closure_disjoint (isCompact_range b.isEmbedding.continuous)
      (hBase_cpt.isClosed.union hGall_cpt.isClosed)
      (Disjoint.union_right hb_disj_base (disjoint_iUnion_right.mpr hb_disj_G))
  -- Step 1: Thin `C` into `V_pre := (K_keep ∪ T6.baseCarrier ∪ closure U_A2)ᶜ`, then put in simultaneous GP with `G 0..m-1`!
  let K_pre : Set M := K_keep ∪ T6.baseCarrier ∪ closure U_A2
  have hKpre_cl : IsClosed K_pre := (hKkeep_cpt.isClosed.union hBase_cpt.isClosed).union isClosed_closure
  have hC_disj_Kpre : Disjoint (range C.disc.core) K_pre :=
    (hC_disj_Kkeep.union_right hC_disj_base).union_right hUA2_cl_disj_C.symm
  have hb_disj_Kpre : Disjoint (range b.map) K_pre :=
    (hb_disj_Kkeep.union_right hb_disj_base).union_right hUA2_cl_disj_b.symm
  obtain ⟨C₀, hC₀_V, hC₀_sub, hC₀_open_sub, hC₀_core, hC₀_cm, hC₀_col⟩ :=
    close3A_thinNormal_into_open_with_collar C hKpre_cl.isOpen_compl
      hC_disj_Kpre.subset_compl_right hb_disj_Kpre.subset_compl_right
  have hEq_cm : discCoreMap4D C₀.disc = discCoreMap4D C.disc := funext hC₀_cm
  have hC₀_gen : P1BStep2GenericCap P.orient C₀ :=
    ⟨by simpa only [hC₀_cm] using hGen.dp_open,
     hEq_cm.symm ▸ hGen.transverse,
     by simpa only [hC₀_cm] using hGen.no_triple,
     by simpa only [hC₀_core] using hGen.dp_fin⟩
  have hC₀_si : discSelfInterSignSum P.orient C₀.disc = discSelfInterSignSum P.orient C.disc :=
    (fab2_selfInterSignSum_eq_of_engine_equiv P.orient hGen.dp_fin hC₀_gen.dp_fin
      (Equiv.subtypeEquivRight fun p => by
        change (p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2) ↔
          (p.1 ≠ p.2 ∧ C₀.disc.core p.1 = C₀.disc.core p.2)
        simp only [hC₀_core])
      (fun p => by simp only [hEq_cm]; rfl)).symm
  have hC₀_disj_Gbdy : ∀ j : Fin m,
      Disjoint (range C₀.disc.core) ((G j).disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}) := fun j => by
    rw [p1bStep3_outletDisk_core_bdy_eq (G j)]
    have hcore_eq : range C₀.disc.core = range C.disc.core := by ext y; simp [hC₀_core]
    rw [hcore_eq]
    exact hC_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (T6.tower.outlet_subset (s j) hz), rfl⟩)
  have hC₀bdy_disj_G : ∀ j : Fin m,
      Disjoint (C₀.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}) (range (G j).disc.disc.core) := fun j =>
    (hb_disj_G j).mono_left (by
      rintro _ ⟨u, hu1, rfl⟩
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact ⟨pa, (C₀.disc.agrees_boundary pa).symm⟩)
  obtain ⟨C₁, hC₁_sub, hC₁_open_sub, hC₁_gen, hC₁_si, hC₁_col, hC₁G_fin, hC₁G_tr, hC₁G_sC, hC₁G_sG, hC₁G_no3⟩ :=
    close3A_cap_genPos_against_fin_caps P.orient C₀ hC₀_gen (fun j => (G j).disc) hG_fin
      hC₀_disj_Gbdy hC₀bdy_disj_G
  have hC₁_disj_Kpre : Disjoint (range C₁.disc.core) K_pre :=
    Set.disjoint_left.mpr fun _ hx hK =>
      hC₀_V (hC₁_sub (C₁.disc.range_core_subset hx)) hK
  have hC₁_open_Ωall : C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all :=
    (hC₁_open_sub.trans hC₀_open_sub).trans hC_open_Ωall
  have hC₁_core_sub : range C₁.disc.core ⊆ range C.disc.framing :=
    C₁.disc.range_core_subset.trans (hC₁_sub.trans hC₀_sub)
  -- Helper: any terminal `u` with `(a₁, a₂) = (i₁, i₂)` has `(terminalBoundary u).support ⊆ (dec.h₂ i₁ i₂).support`
  -- and is disjoint from `r₆(s j₀).regularInterior` and `r₅(s j₀) ∪ r₄(s j₀) ∪ r₃`!
  have hTerm_in_stage6 : ∀ u : T6.tower.Terminal,
      let σ := dec.terminalToSigma u
      (T6.tower.terminalBoundary u).support = ((dec.stage6 σ.1).outletCircle σ.2).support := by
    intro u; dsimp only
    have hu_eq : u = dec.terminalToSigma.symm (dec.terminalToSigma u) := (dec.terminalToSigma.symm_apply_apply u).symm
    conv_lhs => rw [hu_eq, dec.terminalBoundary_symm]
    rcases dec.terminalToSigma u with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    have ha2' : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
    have ha3' : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha2'.sub a₂
    have ha4' : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
    have ha5' : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
    have ha6' : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
    exact (ha6'.entry ao).framedCircle_image_eq
  have hTerm_sub_h2 : ∀ j : Fin m, (T6.tower.terminalBoundary (s j)).support ⊆ (dec.h₂ i₁ i₂).support := by
    intro j; rw [hTerm_in_stage6 (s j)]
    have hh := hs_handle j
    rcases hσ : dec.terminalToSigma (s j) with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    rw [hσ] at hh; dsimp only at hh; cases hh
    dsimp only [SixLevelTowerDecomp.stage6]
    have h65 : (dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.image ⊆ (dec.h₅ i₁ i₂ a₃ a₄ a₅).support :=
      congrArg Tower.support (dec.eq₆ i₁ i₂ a₃ a₄ a₅) ▸ (dec.r₆ i₁ i₂ a₃ a₄ a₅).body.trans (Tower.stage _)
    have h54 : (dec.h₅ i₁ i₂ a₃ a₄ a₅).support ⊆ (dec.h₄ i₁ i₂ a₃ a₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ a₃ a₄) ▸ Tower.child_subset _ a₅
    have h43 : (dec.h₄ i₁ i₂ a₃ a₄).support ⊆ (dec.h₃ i₁ i₂ a₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ a₃) ▸ Tower.child_subset _ a₄
    have h32 : (dec.h₃ i₁ i₂ a₃).support ⊆ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ a₃
    exact (((((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans sdiff_subset).trans h65).trans h54).trans (h43.trans h32)
  have hTerm_disj_target : ∀ j j₀ : Fin m,
      let σ₀ := dec.terminalToSigma (s j₀)
      let r6₀ := dec.r₆ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1 σ₀.1.2.2.2.2
      let r5₀ := dec.r₅ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1
      let r4₀ := dec.r₄ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1
      Disjoint (T6.tower.terminalBoundary (s j)).support
        (r6₀.surface.parametrization '' r6₀.surface.sites.regularInterior) ∧
      Disjoint (T6.tower.terminalBoundary (s j)).support
        (r5₀.surface.image ∪ r4₀.surface.image ∪ r₃.surface.image) := by
    intro j j₀; dsimp only
    rw [hTerm_in_stage6 (s j)]
    have hh := hs_handle j
    have hh0 := hs_handle j₀
    rcases hσ : dec.terminalToSigma (s j) with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
    rcases hσ0 : dec.terminalToSigma (s j₀) with ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, bo⟩
    rw [hσ] at hh; rw [hσ0] at hh0; dsimp only at hh hh0; cases hh; cases hh0
    dsimp only [SixLevelTowerDecomp.stage6]
    have ha4a : (Tower.attach (dec.r₄ i₁ i₂ a₃) (dec.h₄ i₁ i₂ a₃)).Admissible := dec.eq₄ i₁ i₂ a₃ ▸ ha₃.sub a₃
    have ha5a : (Tower.attach (dec.r₅ i₁ i₂ a₃ a₄) (dec.h₅ i₁ i₂ a₃ a₄)).Admissible := dec.eq₅ i₁ i₂ a₃ a₄ ▸ ha4a.sub a₄
    have h_int5 : ((dec.r₆ i₁ i₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ i₁ i₂ a₃ a₄ a₅).interiorSupport :=
      ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
        (subset_union_left.trans (congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
    have h_int4 : (dec.h₅ i₁ i₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ a₃ a₄).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ a₃ a₄) ▸ ((dec.h₅ i₁ i₂ a₃ a₄ a₅).nostrict.trans (ha5a.inside a₅))
    have h_int3 : (dec.h₄ i₁ i₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ a₃).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ a₃) ▸ ((dec.h₄ i₁ i₂ a₃ a₄).nostrict.trans (ha4a.inside a₄))
    have hR4b_h3 : (dec.r₄ i₁ i₂ b₃).surface.image ⊆ (dec.h₃ i₁ i₂ b₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ (dec.r₄ i₁ i₂ b₃).body.trans (Tower.stage _)
    have hR5b_h4 : (dec.r₅ i₁ i₂ b₃ b₄).surface.image ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ (dec.r₅ i₁ i₂ b₃ b₄).body.trans (Tower.stage _)
    have hR6b_h5 : (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.image ⊆ (dec.h₅ i₁ i₂ b₃ b₄ b₅).support :=
      congrArg Tower.support (dec.eq₆ i₁ i₂ b₃ b₄ b₅) ▸ (dec.r₆ i₁ i₂ b₃ b₄ b₅).body.trans (Tower.stage _)
    have hh5b_h4 : (dec.h₅ i₁ i₂ b₃ b₄ b₅).support ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
      congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ Tower.child_subset _ b₅
    have hh4b_h3 : (dec.h₄ i₁ i₂ b₃ b₄).support ⊆ (dec.h₃ i₁ i₂ b₃).support :=
      congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ Tower.child_subset _ b₄
    have hReg_sub : (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.parametrization '' (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.sites.regularInterior ⊆
        (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.image := image_mono (by exact fun _ hx => hx.1.1)
    refine ⟨?_, ?_⟩
    · by_cases h3 : a₃ = b₃
      · subst h3
        by_cases h4 : a₄ = b₄
        · subst h4
          by_cases h5 : a₅ = b₅
          · subst h5
            rw [disjoint_left]; rintro _ hmem ⟨x, hx_reg, rfl⟩
            rw [TowerStage.outletCircle, ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.outgoingBoundary ao.1).image_eq_range_circle] at hmem
            obtain ⟨v, hv⟩ := hmem
            rw [(dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.circle_outgoingBoundary ao.1] at hv
            have hxx := (dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.embeddingOn_parametrization.injOn hx_reg.1.1
              ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.sites.axisCircles_subset_interior
                ((dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)).1 hv.symm
            exact hx_reg.2 (hxx ▸ (dec.r₆ i₁ i₂ a₃ a₄ a₅).surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)
          · exact (ha5a.sibling_interior_disjoint h5).mono h_int5 (hReg_sub.trans hR6b_h5)
        · exact (ha4a.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) (hReg_sub.trans (hR6b_h5.trans hh5b_h4))
      · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3)
          (hReg_sub.trans ((hR6b_h5.trans hh5b_h4).trans hh4b_h3))
    · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ((ha₃.interior_disjoint a₃).mono ((h_int5.trans h_int4).trans h_int3) r₃.body)
      · by_cases h3 : a₃ = b₃
        · subst h3
          by_cases h4 : a₄ = b₄
          · subst h4; exact (ha5a.interior_disjoint a₅).mono h_int5 (dec.r₅ i₁ i₂ a₃ a₄).body
          · exact (ha4a.sibling_interior_disjoint h4).mono (h_int5.trans h_int4) hR5b_h4
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) (hR5b_h4.trans hh4b_h3)
      · by_cases h3 : a₃ = b₃
        · subst h3; exact (ha4a.interior_disjoint a₄).mono (h_int5.trans h_int4) (dec.r₄ i₁ i₂ a₃).body
        · exact (ha₃.sibling_interior_disjoint h3).mono ((h_int5.trans h_int4).trans h_int3) hR4b_h3
  -- Step 2: Push `G 0, ..., G (m - 1)` down to `r₃` one by one without touching `closure U_A2`!
  have hLoop : ∀ k : ℕ, k ≤ m →
      ∃ C_k : SmoothCap4D b,
        C_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
        range C_k.disc.core ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W ∧
        P1BStep2GenericCap P.orient C_k ∧
        discSelfInterSignSum P.orient C_k.disc = discSelfInterSignSum P.orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_k.disc.core) K_keep ∧
        Disjoint (range C_k.disc.core) (closure U_A2) ∧
        Disjoint (range C_k.disc.core) (T6.baseCarrier \ T6.Φ '' r₃.surface.image) ∧
        P1BStep2GoodSurfaceHits P.orient C_k r₃.surface T6.Φ ∧
        (∀ j : Fin m, j.1 < k → Disjoint (range C_k.disc.core) (range (G j).disc.disc.core)) ∧
        (∀ j : Fin m, k ≤ j.1 →
          {p : ClosedD2 × ClosedD2 | C_k.disc.core p.1 = (G j).disc.disc.core p.2}.Finite ∧
          (∀ x y : ClosedD2, C_k.disc.core x = (G j).disc.disc.core y →
            ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
            manifoldTransverseSign4D P.orient (discCoreMap4D C_k.disc) (discCoreMap4D (G j).disc.disc) x.1 y.1 ≠ 0) ∧
          (∀ x y : ClosedD2, C_k.disc.core x = (G j).disc.disc.core y →
            ∀ v : ClosedD2, C_k.disc.core v = C_k.disc.core x → v = x) ∧
          (∀ x y : ClosedD2, C_k.disc.core x = (G j).disc.disc.core y →
            ∀ w : ClosedD2, (G j).disc.disc.core w = (G j).disc.disc.core y → w = y) ∧
          (∀ j' : Fin m, j' ≠ j →
            Disjoint (range C_k.disc.core ∩ range (G j).disc.disc.core) (range (G j').disc.disc.core))) := by
    intro k; induction k with
    | zero =>
      intro _
      have hC₁_disj_base : Disjoint (range C₁.disc.core) T6.baseCarrier :=
        hC₁_disj_Kpre.mono_right (subset_union_right.trans subset_union_left)
      refine ⟨C₁, hC₁_open_Ωall, hC₁_core_sub.trans (subset_union_left.trans subset_union_left),
        hC₁_gen, hC₁_si.trans hC₀_si, hC₁_col.trans hC₀_col,
        hC₁_disj_Kpre.mono_right (subset_union_left.trans subset_union_left),
        hC₁_disj_Kpre.mono_right subset_union_right,
        hC₁_disj_base.mono_right sdiff_subset,
        close3A_goodHits_of_disjoint C₁ r₃.surface T6.Φ
          (hC₁_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hR3_T hz), rfl⟩)),
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun j _ => ⟨hC₁G_fin j, hC₁G_tr j, hC₁G_sC j, hC₁G_sG j, fun j' hne => hC₁G_no3 j j' hne.symm⟩⟩
    | succ k ih =>
      intro hkle
      obtain ⟨C_k, hCk_fr, hCk_co, hCk_gen, hCk_si, hCk_col, hCk_Kkeep, hCk_UA2, hCk_base, hCk_r3,
          hCk_done, hCk_rem⟩ := ih (Nat.le_of_succ_le hkle)
      let j₀ : Fin m := ⟨k, hkle⟩
      obtain ⟨hCG0_fin, hCG0_tr, hCG0_sC, hCG0_sG, hCG0_no3⟩ := hCk_rem j₀ le_rfl
      let K_other_G : Set M := ⋃ (j : Fin m) (_ : j ≠ j₀), range (G j).disc.disc.core
      have hKoth_cl : IsClosed K_other_G :=
        (isCompact_iUnion fun j => isCompact_iUnion fun _ => isCompact_range (G j).disc.disc.core.continuous).isClosed
      let K_prot : Set M := K_keep ∪ closure U_A2 ∪ K_other_G
      have hKprot_cl : IsClosed K_prot := (hKkeep_cpt.isClosed.union isClosed_closure).union hKoth_cl
      have hKprot_G_fin : {u : ClosedD2 | (G j₀).disc.disc.core u ∈ K_prot}.Finite := by
        have hsub : {u : ClosedD2 | (G j₀).disc.disc.core u ∈ K_prot} ⊆
            {u : ClosedD2 | (G j₀).disc.disc.core u ∈ K_keep} ∪
              ⋃ (j : Fin m) (_ : j ≠ j₀), Prod.fst '' {p : ClosedD2 × ClosedD2 |
                (j₀, p.1) ≠ (j, p.2) ∧ (G j₀).disc.disc.core p.1 = (G j).disc.disc.core p.2} := by
          intro u hu
          rcases hu with (hK | hU) | hO
          · exact Or.inl hK
          · exact (disjoint_left.mp (hUA2_cl_disj_G j₀) hU ⟨u, rfl⟩).elim
          · obtain ⟨j, hne, ⟨w, hw⟩⟩ := mem_iUnion₂.mp hO
            exact Or.inr (mem_iUnion₂.mpr ⟨j, hne, ⟨(u, w), ⟨fun h => hne (congrArg Prod.fst h).symm, hw.symm⟩, rfl⟩⟩)
        exact ((hKkeep_G_fin j₀).union (finite_iUnion fun j => finite_iUnion fun _ => (hG_fin j₀ j).image Prod.fst)).subset hsub
      have hCG0_disj_Kprot : Disjoint (range C_k.disc.core ∩ range (G j₀).disc.disc.core) K_prot := by
        rw [disjoint_union_right, disjoint_union_right]
        exact ⟨⟨hCk_Kkeep.mono_left inter_subset_left, hCk_UA2.mono_left inter_subset_left⟩,
          disjoint_iUnion₂_right.mpr fun j hne => hCG0_no3 j hne⟩
      have hG_disj_sBdy_other : ∀ j : Fin m, j ≠ j₀ →
          Disjoint (range (G j).disc.disc.core) (T6.Φ '' (T6.tower.terminalBoundary (s j₀)).support) := by
        intro j hne; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
        by_cases hu : ‖(u : Euc2)‖ < 1
        · have hcore : (G j).disc.disc.core u = (G j).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
            ((G j).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hG_open_own j u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl (T6.tower.outlet_subset (s j₀) hz), rfl⟩)
        · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
          have hmem : T6.Φ z ∈ T6.Φ '' (T6.tower.terminalBoundary (s j)).support := by
            rw [← p1bStep3_outletDisk_core_bdy_eq (G j)]; exact hEq ▸ ⟨u, hu1, rfl⟩
          obtain ⟨w, hw, hwEq⟩ := hmem
          have hwz := T6.injective (hT_sub_W (T6.tower.outlet_subset (s j) hw))
            (hT_sub_W (T6.tower.outlet_subset (s j₀) hz)) hwEq
          exact disjoint_left.mp (p1bStep3_terminalBoundary_pw T6.admissible T6.levels T6.uncapped_nonempty
            (fun h => hne (hs_inj h))) (hwz ▸ hw) hz
      have hKprot_disj_sBdy : Disjoint K_prot (T6.Φ '' (T6.tower.terminalBoundary (s j₀)).support) := by
        rw [disjoint_union_left, disjoint_union_left]
        refine ⟨⟨hKkeep_disj_h2.mono_right (image_mono (hTerm_sub_h2 j₀)),
          hUA2_cl_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (T6.tower.outlet_subset (s j₀) hz), rfl⟩)⟩,
          disjoint_iUnion₂_left.mpr hG_disj_sBdy_other⟩
      have hSub_h2_target :
          let σ₀ := dec.terminalToSigma (s j₀)
          let r6₀ := dec.r₆ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1 σ₀.1.2.2.2.2
          let r5₀ := dec.r₅ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1
          let r4₀ := dec.r₄ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1
          (r6₀.surface.parametrization '' r6₀.surface.sites.regularInterior) ⊆ (dec.h₂ i₁ i₂).support ∧
          (r5₀.surface.image ∪ r4₀.surface.image ∪ r₃.surface.image) ⊆ (dec.h₂ i₁ i₂).support := by
        dsimp only
        have hh0 := hs_handle j₀
        rcases hσ0 : dec.terminalToSigma (s j₀) with ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, bo⟩
        rw [hσ0] at hh0; dsimp only at hh0; cases hh0
        have h65 : (dec.r₆ i₁ i₂ b₃ b₄ b₅).surface.image ⊆ (dec.h₅ i₁ i₂ b₃ b₄ b₅).support :=
          congrArg Tower.support (dec.eq₆ i₁ i₂ b₃ b₄ b₅) ▸ (dec.r₆ i₁ i₂ b₃ b₄ b₅).body.trans (Tower.stage _)
        have h54 : (dec.h₅ i₁ i₂ b₃ b₄ b₅).support ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
          congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ Tower.child_subset _ b₅
        have h43 : (dec.h₄ i₁ i₂ b₃ b₄).support ⊆ (dec.h₃ i₁ i₂ b₃).support :=
          congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ Tower.child_subset _ b₄
        have h32 : (dec.h₃ i₁ i₂ b₃).support ⊆ (dec.h₂ i₁ i₂).support :=
          congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ b₃
        have hR5 : (dec.r₅ i₁ i₂ b₃ b₄).surface.image ⊆ (dec.h₄ i₁ i₂ b₃ b₄).support :=
          congrArg Tower.support (dec.eq₅ i₁ i₂ b₃ b₄) ▸ (dec.r₅ i₁ i₂ b₃ b₄).body.trans (Tower.stage _)
        have hR4 : (dec.r₄ i₁ i₂ b₃).surface.image ⊆ (dec.h₃ i₁ i₂ b₃).support :=
          congrArg Tower.support (dec.eq₄ i₁ i₂ b₃) ▸ (dec.r₄ i₁ i₂ b₃).body.trans (Tower.stage _)
        exact ⟨(image_mono (by exact fun _ hx => hx.1.1)).trans (((h65.trans h54).trans h43).trans h32),
          union_subset (union_subset ((hR5.trans h43).trans h32) (hR4.trans h32)) hR3_sub_h2⟩
      have hG_disj_r6_r345 : ∀ j : Fin m,
          let σ₀ := dec.terminalToSigma (s j₀)
          let r6₀ := dec.r₆ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1 σ₀.1.2.2.2.2
          let r5₀ := dec.r₅ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1 σ₀.1.2.2.2.1
          let r4₀ := dec.r₄ σ₀.1.1 σ₀.1.2.1 σ₀.1.2.2.1
          Disjoint (range (G j).disc.disc.core) (T6.Φ '' (r6₀.surface.parametrization '' r6₀.surface.sites.regularInterior)) ∧
          Disjoint (range (G j).disc.disc.core) (T6.Φ '' (r5₀.surface.image ∪ r4₀.surface.image ∪ r₃.surface.image)) := by
        intro j; dsimp only
        obtain ⟨hd6, hd345⟩ := hTerm_disj_target j j₀
        have hlift : ∀ {S_t : Set complexTwoSpace}, S_t ⊆ (dec.h₂ i₁ i₂).support →
            Disjoint (T6.tower.terminalBoundary (s j)).support S_t →
            Disjoint (range (G j).disc.disc.core) (T6.Φ '' S_t) := by
          intro S_t hSt hD; rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
          have hzT : z ∈ T6.tower.support := hsub_h1 (hsub_h2 (hSt hz))
          by_cases hu : ‖(u : Euc2)‖ < 1
          · have hcore : (G j).disc.disc.core u = (G j).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
              ((G j).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
            exact hG_open_own j u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨z, Or.inl hzT, rfl⟩)
          · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
            have hmem : T6.Φ z ∈ T6.Φ '' (T6.tower.terminalBoundary (s j)).support := by
              rw [← p1bStep3_outletDisk_core_bdy_eq (G j)]; exact hEq ▸ ⟨u, hu1, rfl⟩
            obtain ⟨w, hw, hwEq⟩ := hmem
            have hwz := T6.injective (hT_sub_W (T6.tower.outlet_subset (s j) hw)) (hT_sub_W hzT) hwEq
            exact disjoint_left.mp hD (hwz ▸ hw) hz
        exact ⟨hlift hSub_h2_target.1 hd6, hlift hSub_h2_target.2 hd345⟩
      have hKprot_disj_r6Reg : Disjoint K_prot
          (T6.Φ '' ((dec.r₆ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.1 (dec.terminalToSigma (s j₀)).1.2.2.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.2.2).surface.parametrization ''
            (dec.r₆ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.1 (dec.terminalToSigma (s j₀)).1.2.2.2.1
            (dec.terminalToSigma (s j₀)).1.2.2.2.2).surface.sites.regularInterior)) := by
        rw [disjoint_union_left, disjoint_union_left]
        refine ⟨⟨hKkeep_disj_h2.mono_right (image_mono hSub_h2_target.1),
          hUA2_cl_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hsub_h1 (hsub_h2 (hSub_h2_target.1 hz))), rfl⟩)⟩,
          disjoint_iUnion₂_left.mpr fun j _ => (hG_disj_r6_r345 j).1⟩
      have hKprot_disj_r345 : Disjoint K_prot
          (T6.Φ '' ((dec.r₅ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
              (dec.terminalToSigma (s j₀)).1.2.2.1 (dec.terminalToSigma (s j₀)).1.2.2.2.1).surface.image ∪
            (dec.r₄ (dec.terminalToSigma (s j₀)).1.1 (dec.terminalToSigma (s j₀)).1.2.1
              (dec.terminalToSigma (s j₀)).1.2.2.1).surface.image ∪
            r₃.surface.image)) := by
        rw [disjoint_union_left, disjoint_union_left]
        refine ⟨⟨hKkeep_disj_h2.mono_right (image_mono hSub_h2_target.2),
          hUA2_cl_disj_base.mono_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (hsub_h1 (hsub_h2 (hSub_h2_target.2 hz))), rfl⟩)⟩,
          disjoint_iUnion₂_left.mpr fun j _ => (hG_disj_r6_r345 j).2⟩
      let X_keep : Set M := ⋃ (j : Fin m) (_ : k + 1 ≤ j.1), (range C_k.disc.core ∩ range (G j).disc.disc.core)
      have hX_fin : X_keep.Finite :=
        finite_iUnion fun j => finite_iUnion fun hge =>
          ((hCk_rem j (Nat.le_of_succ_le hge)).1.image (fun p => C_k.disc.core p.1)).subset
            (by rintro _ ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩; exact ⟨(u, w), hw.symm, rfl⟩)
      have hX_disj_G0 : Disjoint X_keep (range (G j₀).disc.disc.core) :=
        disjoint_iUnion₂_left.mpr fun j hge =>
          (hCk_rem j (Nat.le_of_succ_le hge)).2.2.2.2 j₀ (fun h => by have hv := congrArg Fin.val h; dsimp only [j₀] at hv; omega)
      have hX_disj_base : Disjoint X_keep T6.baseCarrier :=
        disjoint_iUnion₂_left.mpr fun j hge => Set.disjoint_left.mpr (by
          rintro _ ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩ hB
          have hw_lt : ‖w.1‖ < 1 := ((hCk_rem j (Nat.le_of_succ_le hge)).2.1 u w hw.symm).2.1
          have hcore : (G j).disc.disc.core w = (G j).disc.disc.extMap (euc2ProdToEuc4 (w.1, 0)) :=
            ((G j).disc.disc.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          exact hG_open_own j w.1 hw_lt (hcore ▸ hw ▸ hB))
      obtain ⟨Φ, C_next, O_X, hOX_o, hX_OX, hΦ_out, hΦ_fix, hΦ_OX, _, _, hFr_open_sub, hCo_eq, hCo_pt,
          hNext_gen, hNext_si, hNext_col, hNext_disj_G0, hNext_base, hNext_r3⟩ :=
        close3A_push_one_cap7_to_r3 T6 dec hCol_l i₁ i₂ (s j₀) (hs_handle j₀) (G j₀)
          (by simpa [ne_eq, Prod.mk.injEq, true_and] using hG_fin j₀ j₀) (hG_open_own j₀)
          C_k hCk_gen hCk_r3 hCk_base hCG0_fin hCG0_tr hCG0_sC hCG0_sG
          hΩs_open (hG_Ωs j₀) hΩW_open hΩW_h2 hObdy_o hObdy_bdy
          (hObdy_disj.mono_right (union_subset subset_union_left (subset_iUnion (fun j => range (G j).disc.disc.core) j₀ |>.trans subset_union_right)))
          hKprot_cl hKprot_G_fin hCG0_disj_Kprot hKprot_disj_sBdy hKprot_disj_r6Reg hKprot_disj_r345
          hX_fin hX_disj_G0 hX_disj_base
      have hNext_co : range C_next.disc.core ⊆ range C.disc.framing ∪ Ω_sub1E ∪ Ω_W := by
        rw [hCo_eq]; rintro _ ⟨y, hyCk, rfl⟩
        by_cases hm : y ∈ Ω_sub1E ∪ Ω_W
        · have hΦm : Φ y ∈ Ω_sub1E ∪ Ω_W := by
            by_contra hnot
            exact hnot ((Φ.injective (hΦ_out (Φ y) hnot)).symm ▸ hm)
          rcases hΦm with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · rw [hΦ_out y hm]; exact hCk_co hyCk
      have hNext_Kkeep : Disjoint (range C_next.disc.core) K_keep := by
        rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK
        have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inl (Or.inl hK))))
        exact disjoint_left.mp hCk_Kkeep hy (Φ.injective hfix.symm ▸ hK)
      have hNext_UA2 : Disjoint (range C_next.disc.core) (closure U_A2) := by
        rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hU
        have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inl (Or.inr hU))))
        exact disjoint_left.mp hCk_UA2 hy (Φ.injective hfix.symm ▸ hU)
      have hNext_done : ∀ j : Fin m, j.1 < k + 1 → Disjoint (range C_next.disc.core) (range (G j).disc.disc.core) := by
        intro j hlt
        by_cases hjk : j.1 = k
        · have hj0 : j = j₀ := Fin.ext hjk; rw [hj0]; exact hNext_disj_G0
        · have hj_lt : j.1 < k := by omega
          have hj_ne : j ≠ j₀ := fun h => hjk (congrArg Fin.val h)
          rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hGj
          have hfix := hΦ_fix _ (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj_ne, hGj⟩))))
          exact disjoint_left.mp (hCk_done j hj_lt) hy (Φ.injective hfix.symm ▸ hGj)
      have hNext_rem : ∀ j : Fin m, k + 1 ≤ j.1 →
          {p : ClosedD2 × ClosedD2 | C_next.disc.core p.1 = (G j).disc.disc.core p.2}.Finite ∧
          (∀ x y : ClosedD2, C_next.disc.core x = (G j).disc.disc.core y →
            ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
            manifoldTransverseSign4D P.orient (discCoreMap4D C_next.disc) (discCoreMap4D (G j).disc.disc) x.1 y.1 ≠ 0) ∧
          (∀ x y : ClosedD2, C_next.disc.core x = (G j).disc.disc.core y →
            ∀ v : ClosedD2, C_next.disc.core v = C_next.disc.core x → v = x) ∧
          (∀ x y : ClosedD2, C_next.disc.core x = (G j).disc.disc.core y →
            ∀ w : ClosedD2, (G j).disc.disc.core w = (G j).disc.disc.core y → w = y) ∧
          (∀ j' : Fin m, j' ≠ j →
            Disjoint (range C_next.disc.core ∩ range (G j).disc.disc.core) (range (G j').disc.disc.core)) := by
        intro j hge
        have hj_ne : j ≠ j₀ := fun h => by have hv := congrArg Fin.val h; dsimp only [j₀] at hv; omega
        obtain ⟨hF, hT, hSC, hSG, hNo3⟩ := hCk_rem j (Nat.le_of_succ_le hge)
        obtain ⟨hInter, hF', hT', hSC', hSG'⟩ :=
          close3A_cap_gp_preserved_by_diffeo Φ (G j).disc hCo_pt
            (fun x hx => hΦ_fix x (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj_ne, hx⟩)))))
            hOX_o (subset_iUnion₂_of_subset j hge Subset.rfl |>.trans hX_OX) hΦ_OX hF hT hSC hSG
        exact ⟨hF', hT', hSC', hSG', fun j' hne' => hInter ▸ hNo3 j' hne'⟩
      refine ⟨C_next,
        hFr_open_sub.trans (union_subset (union_subset hCk_fr hΩs_sub_Ωall) hΩW_sub_Ωall),
        hNext_co, hNext_gen, hNext_si.trans hCk_si, hNext_col.trans hCk_col,
        hNext_Kkeep, hNext_UA2, hNext_base, hNext_r3, hNext_done, hNext_rem⟩
  obtain ⟨C_m, hCm_fr, hCm_co, hCm_gen, hCm_si, hCm_col, hCm_Kkeep, hCm_UA2, hCm_base, hCm_r3,
      hCm_done, _⟩ := hLoop m le_rfl
  -- Step 3: Clear ALL accumulated hits of `C_m` on `r₃ = dec.r₃ i₁ i₂` in ONE shot via `hDS_r3` + `close3A_slide_and_clear_surface_hits_reg`!
  let S_sib1 : Set complexTwoSpace := ⋃ j : r₁.Outlet, if j ≠ i₁ then (dec.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : r₂.Outlet, if j ≠ i₂ then (dec.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := r₁.surface.image ∪ S_sib1 ∪ r₂.surface.image ∪ S_sib2
  let S_kids3 : Set complexTwoSpace := ⋃ j : r₃.Outlet, (dec.h₃ i₁ i₂ j).support
  have hT_split3 : T6.tower.support = S_out3 ∪ r₃.surface.image ∪ S_kids3 := by
    have h1 : T6.tower.support = r₁.surface.image ∪ S_sib1 ∪ (dec.h₁ i₁).support :=
      congrArg Tower.support dec.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (dec.h₁ i₁).support = r₂.surface.image ∪ S_sib2 ∪ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (dec.h₂ i₁ i₂).support = r₃.surface.image ∪ S_kids3 := by
      rw [dec.eq₃ i₁ i₂]; simp [Tower.support, TowerStage.support, TowerStage.capInteriors, S_kids3, r₃]
    rw [h1, h2, h3]; simp only [S_out3, union_assoc]
  have hSout3_sub : S_out3 ⊆ T6.tower.support := by
    rw [hT_split3]; exact subset_union_left.trans subset_union_left
  have hSkids3_sub : S_kids3 ⊆ T6.tower.support := by
    rw [hT_split3]; exact subset_union_right
  have hSout3_cpt : IsCompact S_out3 :=
    ((r₁.surface.isCompact_image.union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₁ j).compact_support; exact isCompact_empty)).union
      r₂.surface.isCompact_image).union
      (isCompact_iUnion fun j => by split_ifs; exact (dec.h₂ i₁ j).compact_support; exact isCompact_empty)
  have hSkids3_cpt : IsCompact S_kids3 := isCompact_iUnion fun j => (dec.h₃ i₁ i₂ j).compact_support
  let K_colL : Set M := range T6.collar.collarMap ∪ T6.Φ '' T6.L
  have hKcolL_cpt : IsCompact K_colL :=
    (isCompact_range T6.collar.isEmbedding.continuous).union
      (T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub)))
  let K_base_rest : Set M := K_colL ∪ T6.Φ '' (S_out3 ∪ S_kids3)
  have hKbr_cpt : IsCompact K_base_rest :=
    hKcolL_cpt.union ((hSout3_cpt.union hSkids3_cpt).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset hSout3_sub hSkids3_sub).trans hT_sub_W)))
  have hKbr_sub_base : K_base_rest ⊆ T6.baseCarrier :=
    union_subset (union_subset subset_union_right (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inr hz, rfl⟩))
      (by rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (union_subset hSout3_sub hSkids3_sub hz), rfl⟩)
  have hBase_eq_union : T6.baseCarrier ⊆ K_base_rest ∪ T6.Φ '' r₃.surface.image := by
    rintro _ (⟨z, hzT | hzL, rfl⟩ | hcol)
    · rw [hT_split3] at hzT
      rcases hzT with (ho | hr) | hk
      · exact Or.inl (Or.inr ⟨z, Or.inl ho, rfl⟩)
      · exact Or.inr ⟨z, hr, rfl⟩
      · exact Or.inl (Or.inr ⟨z, Or.inr hk, rfl⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨z, hzL, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl hcol))
  have hKbr_disj_r3Reg : Disjoint K_base_rest
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    have hR3_int_h2 : r₃.surface.interiorImage ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (subset_union_left.trans (Tower.stageInterior_subset _))
    have hh2_int_h1 : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))
    have hSout3_disj_h2 : Disjoint S_out3 (dec.h₂ i₁ i₂).interiorSupport := by
      rw [disjoint_union_left, disjoint_union_left, disjoint_union_left]
      refine ⟨⟨⟨(ha₁.interior_disjoint i₁).symm.mono r₁.body hh2_int_h1, ?_⟩,
        (ha₂.interior_disjoint i₂).symm.mono_left r₂.body⟩, ?_⟩
      · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) (hh2_int_h1 hx2) hj
        · exact hj
      · rw [disjoint_left]; intro x hx hx2; obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        split_ifs at hj with hji
        · exact disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hx2 hj
        · exact hj
    rw [disjoint_union_left]
    refine ⟨(hCol_l i₁).mono_right (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans hR3_sub_h2 |>.trans hsub_h2)), ?_⟩
    rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    have hzx := T6.injective (hT_sub_W (union_subset hSout3_sub hSkids3_sub hz))
      (hR3_W (mem_image_of_mem _ hx_reg.1.1)) hEq.symm
    rcases hz with ho | hk
    · exact disjoint_left.mp hSout3_disj_h2 ho
        (hzx ▸ hR3_int_h2 (r₃.surface.interiorImage_eq_image ▸ mem_image_of_mem _ hx_reg.1))
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hk
      have hct : z ∈ (dec.h₃ i₁ i₂ j).attachingBoundary.support :=
        ha₃.contact j ▸ ⟨r₃.body (hzx ▸ mem_image_of_mem _ hx_reg.1.1), hj⟩
      rw [(ha₃.entry j).framedCircle_image_eq, (r₃.outletCircle j).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hax : r₃.surface.parametrization x =
          r₃.surface.parametrization (r₃.surface.sites.generatingCircle j.1.1.1 j.1.2 v) := by
        rw [← hzx, ← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary j.1]; rfl
      have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
        (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)).1 hax
      exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles j.1.1.2 j.1.2 v)
  have hCm_disj_Kbr : Disjoint (range C_m.disc.core) K_base_rest := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    by_cases hr3 : C_m.disc.core u ∈ T6.Φ '' r₃.surface.image
    · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hCm_r3.2 u hr3
      exact disjoint_left.mp hKbr_disj_r3Reg hK (hxEq ▸ ⟨_, ⟨x, hx_reg, rfl⟩, rfl⟩)
    · exact disjoint_left.mp hCm_base ⟨u, rfl⟩ ⟨hKbr_sub_base hK, hr3⟩
  have hGall_disj_r3Reg : Disjoint (⋃ j : Fin m, range (G j).disc.disc.core)
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    refine disjoint_iUnion_left.mpr fun j => Set.disjoint_left.mpr ?_
    rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hcore : (G j).disc.disc.core u = (G j).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        ((G j).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hG_open_own j u.1 hu (hcore ▸ hEq ▸ Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hx_reg.1.1)), rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : T6.Φ (r₃.surface.parametrization x) ∈ T6.Φ '' (T6.tower.terminalBoundary (s j)).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (G j)]; exact hEq ▸ ⟨u, hu1, rfl⟩
      obtain ⟨w, hw, hwEq⟩ := hmem
      have hwx := T6.injective (hT_sub_W (T6.tower.outlet_subset (s j) hw))
        (hR3_W (mem_image_of_mem _ hx_reg.1.1)) hwEq
      exact disjoint_left.mp (hTerm_disj_target j j).2 hw (Or.inr (hwx ▸ mem_image_of_mem _ hx_reg.1.1))
  let K_keep_r3 : Set M := K_keep ∪ (⋃ j : Fin m, range (G j).disc.disc.core) ∪ K_base_rest
  have hKkr3_cpt : IsCompact K_keep_r3 := (hKkeep_cpt.union hGall_cpt).union hKbr_cpt
  have hCm_disj_Kkr3 : Disjoint (range C_m.disc.core) K_keep_r3 :=
    (hCm_Kkeep.union_right (disjoint_iUnion_right.mpr fun j => hCm_done j j.2)).union_right hCm_disj_Kbr
  have hKkr3_disj_r3Reg : Disjoint K_keep_r3
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) :=
    ((hKkeep_disj_h2.mono_right (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans hR3_sub_h2))).union_left
      hGall_disj_r3Reg).union_left hKbr_disj_r3Reg
  let K_avoid_DS : Set M := K_keep_r3 ∪ range b.map ∪ range C_m.disc.core
  have hKavoid_cl : IsClosed K_avoid_DS :=
    ((hKkr3_cpt.isClosed.union (isCompact_range b.isEmbedding.continuous).isClosed).union
      (isCompact_range C_m.disc.core.continuous).isClosed)
  have hKavoid_disj_UA2 : Disjoint K_avoid_DS U_A2 := by
    rw [disjoint_union_left, disjoint_union_left, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨⟨⟨hUA2_disj_Kkeep.symm,
      disjoint_iUnion_left.mpr fun j => (hUA2_cl_disj_G j).symm.mono_right subset_closure⟩,
      hUA2_cl_disj_base.symm.mono hKbr_sub_base subset_closure⟩,
      hUA2_cl_disj_b.symm.mono_right subset_closure⟩,
      hCm_UA2.mono_right subset_closure⟩
  have hKavoid_r3_fin : (K_avoid_DS ∩ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)).Finite := by
    have hsub : K_avoid_DS ∩ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) ⊆
        C_m.disc.core '' {u : ClosedD2 | C_m.disc.core u ∈ T6.Φ '' r₃.surface.image} := by
      rintro y ⟨((hKr | hb') | ⟨u, rfl⟩), hyReg⟩
      · exact (disjoint_left.mp hKkr3_disj_r3Reg hKr hyReg).elim
      · exact (disjoint_left.mp hb_disj_base hb' (by
          rcases hyReg with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hx.1.1)), rfl⟩)).elim
      · exact ⟨u, by rcases hyReg with ⟨_, ⟨x, hx, rfl⟩, hEq⟩; exact ⟨_, mem_image_of_mem _ hx.1.1, hEq⟩, rfl⟩
    exact (hCm_r3.1.image C_m.disc.core).subset hsub
  obtain ⟨DS⟩ := hDS_r3 K_avoid_DS hKavoid_cl hKavoid_disj_UA2 hKavoid_r3_fin hCm_r3.1.toFinset.card
  let Z_r3 : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_keep_r3
  have hZ3_disj_r3Reg : Disjoint (closure Z_r3)
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    have hcl : closure Z_r3 = closure O_bdy ∪ OG.obstacleWExt ∪ K_keep_r3 := by
      dsimp only [Z_r3]
      simp only [closure_union, OG.isClosed_obstacleWExt.closure_eq, hKkr3_cpt.isClosed.closure_eq]
    rw [hcl, disjoint_union_left, disjoint_union_left]
    refine ⟨⟨hObdy_disj.mono_right (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact Or.inl (Or.inl ⟨_, Or.inl (hR3_T (mem_image_of_mem _ hx.1.1)), rfl⟩)),
      Set.disjoint_left.mpr (by
        rintro _ hO ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact H5.U_sub_ext l (T6.image_sub ⟨_, hR3_W (mem_image_of_mem _ hx.1.1), rfl⟩) hO)⟩,
      hKkr3_disj_r3Reg⟩
  have hCm_disj_dual : ∀ q : Fin hCm_r3.1.toFinset.card, Disjoint (range C_m.disc.core)
      (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q) := fun q =>
    Set.disjoint_left.mpr fun _ hx hd => (DS.sp_sub q hd).2 (Or.inr hx)
  obtain ⟨C_out, hCout_open_Ω, hCout_co, hCout_gen, hCout_si, hCout_col, hCout_disj_r3, hCout_disj_Kkr3⟩ :=
    close3A_slide_and_clear_surface_hits_reg P.orient C_m r₃.surface
      T6.openW T6.smooth T6.injective T6.regular hR3_W hCm_gen hCm_r3
      hΩW_open hR3_ΩW hΩall_open
      hCm_fr hΩW_sub_Ωall (union_subset hUA2_sub_Ωall hΩW_sub_Ωall)
      hObdy_o hObdy_bdy (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
      hZ3_disj_r3Reg hKkr3_cpt subset_union_right hCm_disj_Kkr3 subset_union_left le_rfl DS hCm_disj_dual
  refine ⟨C_out, hCout_open_Ω,
    hCout_co.trans (union_subset (union_subset (hCm_co.trans (subset_union_left))
      (subset_union_right.trans subset_union_left))
      (union_subset subset_union_right (subset_union_right.trans subset_union_left))),
    hCout_gen, hCout_si.trans hCm_si, hCout_col.trans hCm_col,
    fun j => hCout_disj_Kkr3.mono_right ((subset_iUnion (fun j => range (G j).disc.disc.core) j).trans
      (subset_union_right.trans subset_union_left)),
    (hCout_disj_Kkr3.mono_right subset_union_right).union_right hCout_disj_r3 |>.mono_right hBase_eq_union,
    hCout_disj_Kkr3.mono_right (subset_union_left.trans subset_union_left)⟩

end ClearHandleCap7Pos

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.close3A_cap_genPos_against_fin_caps
#print axioms Poincare4DModern.Core.close3A_push_one_cap7_to_r3
#print axioms Poincare4DModern.Core.close3A_clear_cap_off_handle_cap7Pos
