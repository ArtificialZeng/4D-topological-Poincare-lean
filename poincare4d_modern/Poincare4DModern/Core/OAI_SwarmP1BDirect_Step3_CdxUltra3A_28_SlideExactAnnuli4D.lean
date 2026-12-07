import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_27_PushDownExactAnnuli4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_rem34_sub_chart fplus06c2_rem2_sub_rem34
  fplus06c2_genericCap_of_injective fplus06c2_slide_plane_avoiding_compact_and_balls
  fplus06c2_slide_torus_to_seam_avoiding_compact fplus06c2_mapDiffeoRel_injective from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 3000000 in
/-- The finite-family planar hit-sliding theorem with pointwise preservation
of the full outer annulus in a boundary room. The strengthened invariant is
preserved by each ambient diffeomorphism in the finite sliding loop. -/
theorem cdxUltra3A_slide_preserving_annuli
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {b_F : FramedDiskBoundary M K_obs} (F_patch : CInfFramedDisc b_F) (z_patch : ClosedD2 → ℂ)
    (hF_inj : Function.Injective F_patch.framing)
    (hz_cont : Continuous z_patch) (_hz_inj : Function.Injective z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch x))))
    (hF_transv_of_plane : ∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0)
    {N_g : ℕ} (z_g : Fin N_g → ℂ) {r_g : ℝ} (hrg_pos : 0 < r_g)
    (hBg_sub : ∀ q : Fin N_g, closedBall (z_g q) r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2))
    (hBg_pw : Pairwise fun q₁ q₂ : Fin N_g => Disjoint (closedBall (z_g q₁) r_g) (closedBall (z_g q₂) r_g))
    (x_safe : Euc 2) (hxsafe_open : x_safe ∈ OpenD2)
    (hxsafe_nBg : ∀ q : Fin N_g, z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ ∉ closedBall (z_g q) r_g)
    {n : ℕ} {b_C : Fin n → FramedDiskBoundary M K_obs}
    (C : ∀ i : Fin n, SmoothCap4D (b_C i))
    (hC_inj : ∀ i, Function.Injective (C i).disc.framing)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C i₁).disc.framing) (Set.range (C i₂).disc.framing))
    (hC_good : ∀ i, P1BStep2GoodSurfaceHits orient (C i) S Φ_emb)
    (hC_disj_Bg : ∀ i (q : Fin N_g), Disjoint (Set.range (C i).disc.core)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' closedBall (z_g q) r_g))))
    {Ω_room Z_prot O_bdy : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hObdy_open : IsOpen O_bdy) (hObdy_sub : ∀ i, Set.range (b_C i).map ⊆ O_bdy)
    (hObdy_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin N_g, closedBall (z_g q) r_g)))))
    (hZ_disj_tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))))) :
    ∃ (C' : ∀ i : Fin n, SmoothCap4D (b_C i))
      (m : ℕ) (own : Fin m → Fin n) (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc 2) (r_0 : Fin m → ℝ)
      (hus_open : ∀ k, u_s k ∈ OpenD2),
      (∀ i, Function.Injective (C' i).disc.framing) ∧
      Pairwise (fun i₁ i₂ => Disjoint (Set.range (C' i₁).disc.framing) (Set.range (C' i₂).disc.framing)) ∧
      (∀ i, Set.range (C' i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C' i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C' i).disc.core → x ∈ Set.range (C i).disc.core) ∧
      (∀ i, ∃ s : ℝ, 1 / 2 ≤ s ∧ s < 1 ∧
        ∀ p : StandardHandle, s ≤ ‖(p.1 : Euc2)‖ → (C' i).disc.framing p = (C i).disc.framing p) ∧
      (∀ k, 0 < r_0 k) ∧
      (∀ k, ‖(x_s k : Euc 2)‖ + 6 * r_0 k < 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc 2) - (x_s k₂ : Euc 2)‖) ∧
      Function.Injective u_s ∧
      (∀ k (q : Fin N_g), z_patch ⟨u_s k, ball_subset_closedBall (hus_open k)⟩ ∉ closedBall (z_g q) r_g) ∧
      (∀ k, (C' (own k)).disc.core (x_s k) = F_patch.extMap (euc2ProdToEuc4 (u_s k, 0))) ∧
      (∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C' (own k)).disc)
        (fun u : Euc 2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k)) ∧
      (∀ (i : Fin n) (x : ClosedD2), (C' i).disc.core x ∈ Φ_emb '' S.image →
        ∃ k : Fin m, own k = i ∧ x = x_s k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hBg_rem34 (q : Fin N_g) :
      closedBall (z_g q) r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) :=
    (hBg_sub q).trans (inter_subset_inter_right _ (fplus06c2_rem2_sub_rem34 S.sites))
  have hF_in_S (x : ClosedD2) : F_patch.core x ∈ Φ_emb '' S.image := by
    rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  -- Enumerate ALL hits across all `i : Fin n`:
  let AllHits : Set (Fin n × ClosedD2) := {p | (C p.1).disc.core p.2 ∈ Φ_emb '' S.image}
  have hAllHits_fin : AllHits.Finite := by
    have hEq : AllHits = ⋃ i : Fin n, (fun u : ClosedD2 => (i, u)) '' {u : ClosedD2 | (C i).disc.core u ∈ Φ_emb '' S.image} := by
      ext ⟨i, u⟩; simp [AllHits]
    rw [hEq]; exact Set.finite_iUnion fun i => (hC_good i).1.image _
  let m : ℕ := hAllHits_fin.toFinset.card
  let eHits : Fin m ≃ hAllHits_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let own : Fin m → Fin n := fun k => (eHits k).1.1
  let x_s : Fin m → ClosedD2 := fun k => (eHits k).1.2
  have hHit_inj : Function.Injective (fun k : Fin m => (own k, x_s k)) := fun k₁ k₂ hEq =>
    eHits.injective (Subtype.ext hEq)
  have hHit_mem (k : Fin m) : (C (own k)).disc.core (x_s k) ∈ Φ_emb '' S.image :=
    hAllHits_fin.mem_toFinset.mp (eHits k).2
  -- Pick `m` distinct clean target points `x_t k ∈ OpenD2` on `F_patch` outside all guard balls and existing `C i` hits!
  have hxt_ex : ∃ x_t : Fin m → ClosedD2,
      Function.Injective x_t ∧
      (∀ k : Fin m, (x_t k : Euc 2) ∈ OpenD2) ∧
      (∀ k : Fin m, ∀ q : Fin N_g, z_patch (x_t k) ∉ closedBall (z_g q) r_g) ∧
      (∀ k : Fin m, ∀ i : Fin n, F_patch.core (x_t k) ∉ Set.range (C i).disc.core) := by
    let B_cl : Set ℂ := ⋃ q : Fin N_g, closedBall (z_g q) r_g
    have hBcl_cl : IsClosed B_cl := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hxs_in : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ∈
        {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∩ z_patch ⁻¹' B_clᶜ := by
      refine ⟨hxsafe_open, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨q, hq⟩; exact hxsafe_nBg q hq
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∩ z_patch ⁻¹' B_clᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (hBcl_cl.isOpen_compl.preimage hz_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ hxs_in
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let g_l : Ioo (0 : ℝ) r_l → ClosedD2 := fun t => ⟨x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
          calc ‖x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]‖
              ≤ ‖x_safe‖ + t.1 * 1 := by
                simpa [norm_smul, Real.norm_of_nonneg t.2.1.le, hn1] using norm_add_le x_safe (t.1 • WithLp.toLp 2 ![(1 : ℝ), 0])
            _ ≤ 1 := by have := min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2); linarith [t.2.2, mem_ball_zero_iff.mp hxsafe_open])⟩
      have hgl_inj : Function.Injective g_l := fun a b hEq => Subtype.ext (by
        have h1 := congrArg (fun u : ClosedD2 => (u.1 - x_safe) 0) hEq
        simpa [g_l] using h1)
      have hgl_sub : Set.range g_l ⊆ S_pts := by
        rintro _ ⟨t, rfl⟩
        change dist (x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) x_safe < δ_s
        have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, hn1, mul_one]
        exact t.2.2.trans_le ((min_le_left _ _).trans (by linarith))
      have _ : Infinite (Ioo (0 : ℝ) r_l) := (Ioo_infinite hrl_pos).to_subtype
      exact (Set.infinite_range_of_injective hgl_inj).mono hgl_sub
    let Bad_u : Set ClosedD2 := F_patch.core ⁻¹' (⋃ i : Fin n, Set.range (C i).disc.core ∩ Φ_emb '' S.image)
    have hBad_fin : Bad_u.Finite := by
      have hFc_inj : Function.Injective F_patch.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
      refine (Set.finite_iUnion fun i => ((hC_good i).1.image (C i).disc.core).subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hFc_inj.injOn
    obtain ⟨T_fin, hT_sub, hT_card⟩ := (hSpts_inf.sdiff hBad_fin).exists_subset_card_eq m
    let eT : Fin m ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    refine ⟨fun k => (eT k).1, fun k₁ k₂ hEq => eT.injective (Subtype.ext hEq),
      fun k => (hBδs (hT_sub (eT k).2).1).1,
      fun k q hm => (hBδs (hT_sub (eT k).2).1).2 (mem_iUnion.mpr ⟨q, hm⟩),
      fun k i hmem => (hT_sub (eT k).2).2 (mem_iUnion.mpr ⟨i, hmem, hF_in_S (eT k).1⟩)⟩
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nBg, hxt_nC⟩ := hxt_ex
  choose sO hsO_lo hsO_hi hsO using (fun i : Fin n =>
    cdxUltra3A_outerAnnulus_mem_open (C i) hObdy_open (hObdy_sub i))
  -- Slide hits `0, 1, ..., m - 1` one by one into `F_patch.core (x_t k)`:
  have hSlideLoop : ∀ s : ℕ, s ≤ m →
      ∃ C_s : ∀ i : Fin n, SmoothCap4D (b_C i),
        (∀ i, Function.Injective (C_s i).disc.framing) ∧
        Pairwise (fun i₁ i₂ => Disjoint (Set.range (C_s i₁).disc.framing) (Set.range (C_s i₂).disc.framing)) ∧
        (∀ i, Set.range (C_s i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_s i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_s i).disc.core → x ∈ Set.range (C i).disc.core) ∧
        (∀ i p, sO i ≤ ‖(p.1 : Euc2)‖ → (C_s i).disc.framing p = (C i).disc.framing p) ∧
        (∀ i, P1BStep2GoodSurfaceHits orient (C_s i) S Φ_emb) ∧
        (∀ i (q : Fin N_g), Disjoint (Set.range (C_s i).disc.core)
          (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' closedBall (z_g q) r_g)))) ∧
        (∀ (i : Fin n) (u : ClosedD2), (C_s i).disc.core u ∈ Φ_emb '' S.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k) ∧
        (∀ k : Fin m, k.1 < s →
          (C_s (own k)).disc.core (x_s k) = F_patch.core (x_t k) ∧
          manifoldTransverseSign4D orient (discCoreMap4D (C_s (own k)).disc) (discCoreMap4D F_patch)
            (x_s k).1 (x_t k).1 ≠ 0) ∧
        (∀ k : Fin m, s ≤ k.1 → ∀ i : Fin n, F_patch.core (x_t k) ∉ Set.range (C_s i).disc.core) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨C, hC_inj, hC_pw, fun _ => subset_union_left, fun _ _ _ hx => hx, fun _ _ _ hx => hx,
        (fun _ _ _ => rfl), hC_good, hC_disj_Bg, fun i u => ⟨fun hu => ?_, ?_⟩,
        fun _ hk => (Nat.not_lt_zero _ hk).elim, fun k _ i => hxt_nC k i⟩
      · let k : Fin m := eHits.symm ⟨(i, u), hAllHits_fin.mem_toFinset.mpr hu⟩
        refine ⟨k, ?_, ?_⟩
        · simp [k, own]
        · simp [k, x_s]
      · rintro ⟨k, rfl, rfl⟩; exact hHit_mem k
    | succ s ih =>
      intro hsle
      obtain ⟨C_s, hCs_inj, hCs_pw, hCs_sub, hCs_Zf, hCs_Zc, hCs_ann, hCs_good, hCs_Bg, hCs_hits, hCs_done, hCs_free⟩ :=
        ih (Nat.le_of_succ_le hsle)
      let k₀ : Fin m := ⟨s, hsle⟩
      let i₀ : Fin n := own k₀
      let p_pt : M := (C_s i₀).disc.core (x_s k₀)
      let q_pt : M := F_patch.core (x_t k₀)
      have hp_S : p_pt ∈ Φ_emb '' S.image := (hCs_hits i₀ (x_s k₀)).mpr ⟨k₀, rfl, rfl⟩
      obtain ⟨_, _, x₀, hx₀_reg, hx₀_eq, hx₀_sgn⟩ := (hCs_good i₀).2 (x_s k₀) hp_S
      have hq_eq : q_pt = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch (x_t k₀)))) := (hz_props (x_t k₀)).2
      let K_other : Set M := ⋃ j : {j : Fin n // j ≠ i₀}, Set.range (C_s j.1).disc.core
      have hKoth_cpt : IsCompact K_other :=
        isCompact_iUnion fun j => isCompact_range (C_s j.1).disc.core.continuous
      let X_forb : Set M := (⋃ j : Fin n, Set.range (C_s j).disc.core ∩ Φ_emb '' S.image) \ {p_pt}
      have hXforb_fin : X_forb.Finite :=
        (Set.finite_iUnion fun j => ((hCs_good j).1.image (C_s j).disc.core).subset (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hKoth_S : K_other ∩ Φ_emb '' S.image ⊆ X_forb := by
        rintro y ⟨hyK, hyS⟩
        rcases Set.mem_iUnion.mp hyK with ⟨⟨j, hjne⟩, hyC⟩
        refine ⟨Set.mem_iUnion.mpr ⟨j, hyC, hyS⟩, fun hEq => ?_⟩
        exact Set.disjoint_left.mp (hCs_pw hjne) ((C_s j).disc.range_core_subset hyC)
          ((C_s i₀).disc.range_core_subset (hEq ▸ ⟨x_s k₀, rfl⟩))
      have hOther_X : (Set.range (C_s i₀).disc.core ∩ Φ_emb '' S.image) \ {p_pt} ⊆ X_forb := by
        rintro y ⟨hy, hne⟩; exact ⟨Set.mem_iUnion.mpr ⟨i₀, hy⟩, hne⟩
      have hp_nX : p_pt ∉ X_forb := fun h => h.2 rfl
      have hq_nX : q_pt ∉ X_forb := fun h => by
        rcases Set.mem_iUnion.mp h.1 with ⟨j, hjC, _⟩
        exact hCs_free k₀ le_rfl j hjC
      -- Produce the single-hit (or 2-step torus→seam→plane) slide diffeomorphism `Φ`:
      have hStep_ex : ∃ (Φ : SmoothDiffeo4D M) (O_X O_other : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          IsOpen O_other ∧ K_other ⊆ O_other ∧
          (∀ x ∉ Ω_room, Φ x = x) ∧
          (∀ x ∈ Z_prot, Φ x = x) ∧
          (∀ x ∈ O_X, Φ x = x) ∧
          (∀ x ∈ O_other, Φ x = x) ∧
          Φ p_pt = q_pt ∧
          (Φ '' Set.range (C_s i₀).disc.core) ∩ Φ_emb '' S.image =
            ((Set.range (C_s i₀).disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (fun u => Φ (discCoreMap4D (C_s i₀).disc u))
            (x_s k₀).1 (S.sites.planeInclusion (z_patch (x_t k₀))) ≠ 0 := by
        have hGen_i0 : P1BStep2GenericCap orient (C_s i₀) :=
          fplus06c2_genericCap_of_injective orient (C_s i₀) (hCs_inj i₀)
        have hC_pt : discCoreMap4D (C_s i₀).disc (x_s k₀).1 = p_pt := discCoreMap4D_eq_core _ _
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)),
            S.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, hz₀_eq⟩ := hpl
          have hz₀_nBg : ∀ q : Fin N_g, z₀ ∉ closedBall (z_g q) r_g := fun q hm =>
            Set.disjoint_left.mp (hCs_Bg i₀ q) ⟨x_s k₀, rfl⟩
              ⟨S.parametrization x₀, ⟨S.sites.planeInclusion z₀, ⟨z₀, hm, rfl⟩, hz₀_eq.symm ▸ rfl⟩, hx₀_eq⟩
          have hp_z0 : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) = p_pt := by
            rw [hz₀_eq, hx₀_eq]
          obtain ⟨Φ, C_1, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
              hΦp, hCo_eq, hCo_pt, hHit, hsign⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient (C_s i₀) S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrg_pos hBg_rem34 hBg_pw hz₀_b (hz_props (x_t k₀)).1.1 hz₀_r
              (fplus06c2_rem2_sub_rem34 S.sites (hz_props (x_t k₀)).1.2) hz₀_nBg (hxt_nBg k₀)
              hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) hObdy_Z hK_Z hXforb_fin hKoth_cpt hKoth_S
              hZ_disj_pl (hp_z0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩) (hp_z0.symm ▸ hOther_X)
              (hp_z0.symm ▸ hp_nX) (hq_eq ▸ hq_nX) hGen_i0
          refine ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
            by rwa [hp_z0, ← hq_eq] at hΦp, by rw [← hCo_eq, hHit, hp_z0, ← hq_eq], ?_⟩
          have hs := hsign (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_z0.symm)
          rw [show (fun u => Φ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C_1.disc from (funext hCo_pt).symm,
            hs, hz₀_eq]
          exact hx₀_sgn
        · -- Torus → seam → plane!
          have htor : ∃ p ∈ S.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              S.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases S.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (S.sites.planeInclusion_mem_interior_iff (S.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [S.sites.remainingPlane_iff]; intro q hq hm
                linarith [S.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (S.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, hw₀_eq⟩ := htor
          have hp_w0 : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) = p_pt := by
            rw [hw₀_eq, hx₀_eq]
          have hpq_ne : p_pt ≠ q_pt := fun hEq => hCs_free k₀ le_rfl i₀ (by change q_pt ∈ _; rw [← hEq]; exact ⟨x_s k₀, rfl⟩)
          obtain ⟨θ₀, Φ₁, C₁, O_X1, O_o1, hθ₀_u, hmid_nX1, hOX1_o, hX1_OX1, hOo1_o, hKo1_O,
              hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁_Oo1, hΦ₁p, hCo₁, hCo₁_pt, hHit₁, hsign₁⟩ :=
            fplus06c2_slide_torus_to_seam_avoiding_compact orient (C_s i₀) S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              hp hw₀.1 hw₀.2 hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) hObdy_Z hK_Z
              (hXforb_fin.union (finite_singleton q_pt)) hKoth_cpt (hKoth_S.trans subset_union_left)
              (hZ_disj_tor p hp) (hp_w0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩)
              (hp_w0.symm ▸ hOther_X.trans subset_union_left)
              (hp_w0.symm ▸ fun h => h.elim hp_nX hpq_ne) hGen_i0
          let z_mid : ℂ := p.parametrize θ₀
          let mid_pt : M := Φ_emb (S.parametrization (S.sites.planeInclusion z_mid))
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (S.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_u)))
          have hzmid_r : z_mid ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := S.sites.circle_mem_puncturedDisk hp hθ₀_u
            rw [S.sites.remainingPlane_iff]; intro q hq hm
            linarith [S.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nBg : ∀ q : Fin N_g, z_mid ∉ closedBall (z_g q) r_g := fun q hm => by
            have hr2 := (hBg_sub q hm).2
            exact S.sites.remainingPlane_iff.mp hr2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_u]; norm_num))
          have hOther₁ : (Set.range C₁.disc.core ∩ Φ_emb '' S.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · exact hOther_X (hp_w0 ▸ hy)
            · exact (hne rfl).elim
          have hGen₁ : P1BStep2GenericCap orient C₁ := by
            have hC1_core_inj : Function.Injective C₁.disc.core := fun u v hEq => by
              have h1 : Φ₁ ((C_s i₀).disc.core u) = Φ₁ ((C_s i₀).disc.core v) := by
                have hpt (a : ClosedD2) : C₁.disc.core a = Φ₁ ((C_s i₀).disc.core a) := by
                  rw [← discCoreMap4D_eq_core C₁.disc a, hCo₁_pt a.1, discCoreMap4D_eq_core]
                rw [← hpt u, ← hpt v]; exact hEq
              exact congrArg Prod.fst (hCs_inj i₀ (Φ₁.injective h1))
            refine ⟨fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_, fun u hu v hv _ _ h12 _ => ?_, ?_⟩
            · exfalso
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
                rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
              exact hne (congrArg Subtype.val (hC1_core_inj h1))
            · exfalso
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
                rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
              exact hne (congrArg Subtype.val (hC1_core_inj h1))
            · left
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
                rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12
              exact congrArg Subtype.val (hC1_core_inj h1)
            · suffices hE : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2} = ∅ by
                rw [hE]; exact finite_empty
              ext q; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro hne hEq; exact hne (hC1_core_inj hEq)
          obtain ⟨Φ₂, C₂, O_X2, O_o2, hOX2_o, hX2_OX2, hOo2_o, hKo2_O,
              hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂_Oo2, hΦ₂p, hCo₂, hCo₂_pt, hHit₂, hsign₂⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrg_pos hBg_rem34 hBg_pw hzmid_b (hz_props (x_t k₀)).1.1 hzmid_r
              (fplus06c2_rem2_sub_rem34 S.sites (hz_props (x_t k₀)).1.2) hzmid_nBg (hxt_nBg k₀)
              hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) hObdy_Z hK_Z hXforb_fin hKoth_cpt hKoth_S
              hZ_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hq_eq ▸ hq_nX) hGen₁
          refine ⟨Φ₁.trans Φ₂, O_X1 ∩ O_X2, O_o1 ∩ O_o2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX2_OX2,
            hOo1_o.inter hOo2_o, subset_inter hKo1_O hKo2_O,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Oo1 x hx.1, hΦ₂_Oo2 x hx.2],
            by change Φ₂ (Φ₁ p_pt) = q_pt; rw [← hp_w0, hΦ₁p, hΦ₂p, ← hq_eq], ?_, ?_⟩
          · have hIm : (Φ₁.trans Φ₂) '' Set.range (C_s i₀).disc.core = Set.range C₂.disc.core := by
              rw [hCo₂, hCo₁, ← image_comp]; rfl
            rw [hIm, hHit₂, hHit₁, hp_w0, ← hq_eq]
            ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (h ▸ hOther_X ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC2_eq : (fun u => (Φ₁.trans Φ₂) (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc := by
              funext u; change Φ₂ (Φ₁ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc u
              rw [hCo₂_pt u, hCo₁_pt u]
            have hC1_pt : discCoreMap4D C₁.disc (x_s k₀).1 = mid_pt := by
              rw [hCo₁_pt, hC_pt, ← hp_w0, hΦ₁p]
            rw [hC2_eq, hsign₂ (x_s k₀).1 (x_s k₀).2 hC1_pt,
              hsign₁ (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_w0.symm), hw₀_eq]
            exact hx₀_sgn
      obtain ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
          hΦp, hHit_i0, hSgn_i0⟩ := hStep_ex
      have hΦ_fix_all (i : Fin n) (p : attachingRegion) : Φ ((b_C i).map p) = (b_C i).map p :=
        hΦ_Z _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
      have hΦ_K_all (i : Fin n) : Disjoint (Φ '' Set.range (C_s i).disc.framing) K_obs := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
        have hEq : Φ x = x := Φ.injective (hΦ_Z (Φ x) (hK_Z hK))
        exact Set.disjoint_left.mp (C_s i).disc.disjoint_K hx (hEq ▸ hK)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C_s i).mapDiffeoRel Φ (hΦ_K_all i) (hΦ_fix_all i)
      have hCnext_fr (i : Fin n) : Set.range (C_next i).disc.framing = Φ '' Set.range (C_s i).disc.framing :=
        ((C_s i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).1
      have hCnext_core (i : Fin n) : Set.range (C_next i).disc.core = Φ '' Set.range (C_s i).disc.core :=
        ((C_s i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).2
      have hCnext_core_pt (i : Fin n) (u : ClosedD2) : (C_next i).disc.core u = Φ ((C_s i).disc.core u) := rfl
      have hCnext_other_core (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          (C_next i).disc.core u = (C_s i).disc.core u :=
        hΦ_Ooth _ (hKoth_O (Set.mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_other_ev (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i).disc :=
        p1bStep2_diffeo_ev_eq_at (C_s i) Φ hOoth_o hΦ_Ooth (hKoth_O (Set.mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_i0_other_pt (u : ClosedD2) (hu_ne : u ≠ x_s k₀) (huS : (C_s i₀).disc.core u ∈ Φ_emb '' S.image) :
          (C_next i₀).disc.core u = (C_s i₀).disc.core u ∧
          discCoreMap4D (C_next i₀).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i₀).disc := by
        have hne_pt : (C_s i₀).disc.core u ≠ p_pt := fun hEq =>
          hu_ne (congrArg Prod.fst (hCs_inj i₀ hEq))
        have hmemX : (C_s i₀).disc.core u ∈ O_X := hX_OX (hOther_X ⟨⟨⟨u, rfl⟩, huS⟩, hne_pt⟩)
        exact ⟨hΦ_OX _ hmemX, p1bStep2_diffeo_ev_eq_at (C_s i₀) Φ hOX_o hΦ_OX hmemX⟩
      have hCnext_hits : ∀ (i : Fin n) (u : ClosedD2),
          (C_next i).disc.core u ∈ Φ_emb '' S.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k := by
        intro i u
        by_cases hi : i = i₀
        · subst hi
          constructor
          · intro huS
            have hm : (C_next i₀).disc.core u ∈ ((Set.range (C_s i₀).disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} := by
              rw [← hHit_i0, ← hCnext_core i₀]; exact ⟨⟨u, rfl⟩, huS⟩
            rcases hm with ⟨⟨⟨v, hvEq⟩, hvS⟩, hv_ne⟩ | hEq_q
            · have hvS' : (C_s i₀).disc.core v ∈ Φ_emb '' S.image := hvEq.symm ▸ hvS
              have hv_eq : Φ ((C_s i₀).disc.core v) = (C_s i₀).disc.core v :=
                hΦ_OX _ (hX_OX (hOther_X ⟨⟨⟨v, rfl⟩, hvS'⟩, hvEq.symm ▸ hv_ne⟩))
              have huv : u = v := congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hvEq.symm.trans hv_eq.symm)))
              exact (hCs_hits i₀ u).mp (huv ▸ hvS')
            · have hu0 : u = x_s k₀ :=
                congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hEq_q.trans hΦp.symm)))
              exact ⟨k₀, rfl, hu0⟩
          · rintro ⟨k, hk_own, rfl⟩
            by_cases hk : k = k₀
            · subst hk; rw [hCnext_core_pt i₀ (x_s k₀), hΦp]; exact hF_in_S (x_t k₀)
            · have hu_ne : x_s k ≠ x_s k₀ := fun h => hk (hHit_inj (Prod.ext hk_own h))
              have huS : (C_s i₀).disc.core (x_s k) ∈ Φ_emb '' S.image := (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
              rw [(hCnext_i0_other_pt (x_s k) hu_ne huS).1]; exact huS
        · rw [hCnext_other_core i hi u]; exact hCs_hits i u
      refine ⟨C_next, fun i => fplus06c2_mapDiffeoRel_injective (C_s i) (hCs_inj i) Φ _ _,
        fun i₁ i₂ hne => by
          dsimp only; rw [hCnext_fr i₁, hCnext_fr i₂, Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
          exact Set.disjoint_left.mp (hCs_pw hne) ha (Φ.injective hEq ▸ hb),
        fun i => ?_, fun i x hxZ hxN => ?_, fun i x hxZ hxN => ?_, fun i p hp => ?_, fun i => ?_, fun i q => ?_,
        hCnext_hits, fun k hk => ?_, fun k hk i hmem => ?_⟩
      · rw [hCnext_fr i]; rintro _ ⟨x, hx, rfl⟩
        by_cases hxΩ : x ∈ Ω_room
        · right; by_contra hnout
          exact hnout ((Φ.injective (hΦ_out (Φ x) hnout)).symm ▸ hxΩ)
        · rw [hΦ_out x hxΩ]; exact hCs_sub i hx
      · rw [hCnext_fr i] at hxN; rcases hxN with ⟨y, hy, hyEq⟩
        exact hCs_Zf i x hxZ ((Φ.injective (hyEq.trans (hΦ_Z x hxZ).symm)) ▸ hy)
      · rw [hCnext_core i] at hxN; rcases hxN with ⟨y, hy, hyEq⟩
        exact hCs_Zc i x hxZ ((Φ.injective (hyEq.trans (hΦ_Z x hxZ).symm)) ▸ hy)
      · change Φ ((C_s i).disc.framing p) = _
        rw [hCs_ann i p hp]
        exact hΦ_Z _ (hObdy_Z (hsO i p hp))
      · -- `P1BStep2GoodSurfaceHits orient (C_next i) S Φ_emb`:
        have hFin : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' S.image}.Finite := by
          have hSub : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' S.image} ⊆ Set.range x_s := by
            intro u hu; rcases (hCnext_hits i u).mp hu with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
          exact (Set.finite_range x_s).subset hSub
        refine ⟨hFin, fun u hu => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          by_cases hu0 : u = x_s k₀
          · subst hu0
            have hzt_reg : S.sites.planeInclusion (z_patch (x_t k₀)) ∈ S.sites.regularInterior := by
              have hz := (hz_props (x_t k₀)).1
              have hsrc := fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2)
              exact (S.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz.1)
            refine ⟨((hCs_good i₀).2 (x_s k₀) hp_S).1,
              fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              S.sites.planeInclusion (z_patch (x_t k₀)), hzt_reg,
              hq_eq.symm.trans (hΦp.symm), hSgn_i0⟩
          · have huS : (C_s i₀).disc.core u ∈ Φ_emb '' S.image := by
              rcases (hCnext_hits i₀ u).mp hu with ⟨k, hk_own, rfl⟩
              exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i₀).2 u huS
            have hloc := hCnext_i0_other_pt u hu0 huS
            refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              x, hx_reg, hx_eq.trans hloc.1.symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb x hloc.2]
        · have huS : (C_s i).disc.core u ∈ Φ_emb '' S.image := by rwa [← hCnext_other_core i hi u]
          obtain ⟨huO, _, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i).2 u huS
          refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i (Φ.injective hv)),
            x, hx_reg, hx_eq.trans (hCnext_other_core i hi u).symm, ?_⟩
          rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb x (hCnext_other_ev i hi u)]
      · -- `Disjoint (range (C_next i).core) (Φ_emb '' ... closedBall (z_g q) r_g)`:
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        by_cases hi : i = i₀
        · subst hi
          have hz_surf : S.sites.planeInclusion z ∈ S.sites.surface :=
            (S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites (hBg_rem34 q hzB).2)).mpr
              (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub q hzB).1).le)
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' S.image :=
            hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ hz_surf)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            rw [hCnext_core_pt i₀ (x_s k₀), hΦp, hq_eq] at hEq
            have hz_t := (hz_props (x_t k₀)).1
            have hzt_s : S.sites.planeInclusion (z_patch (x_t k₀)) ∈ S.sites.surface :=
              (S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz_t.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz_t.1).le)
            have hzz := S.sites.diffeoOn_planeInclusion.injOn
              (fplus06c2_rem34_sub_chart S.sites (hBg_rem34 q hzB).2)
              (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz_t.2))
              (S.embeddingOn_parametrization.injOn hz_surf hzt_s
                (hΦ_inj (hImg_sub (mem_image_of_mem _ hz_surf)) (hImg_sub (mem_image_of_mem _ hzt_s)) hEq))
            exact hxt_nBg k₀ q (hzz ▸ hzB)
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' S.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k, hk_own, rfl⟩
              exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at hEq
            exact Set.disjoint_left.mp (hCs_Bg i₀ q) ⟨u, rfl⟩
              ⟨S.parametrization (S.sites.planeInclusion z), ⟨S.sites.planeInclusion z, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        · rw [hCnext_other_core i hi u] at hEq
          exact Set.disjoint_left.mp (hCs_Bg i q) ⟨u, rfl⟩
            ⟨S.parametrization (S.sites.planeInclusion z), ⟨S.sites.planeInclusion z, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
      · -- All `k < s + 1` are now positioned on `F_patch.core (x_t k)` and transverse!
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          obtain ⟨hOld_eq, hOld_sgn⟩ := hCs_done k hlt
          by_cases hown : own k = i₀
          · have hxs_ne : x_s k ≠ x_s k₀ := fun h => hk_ne (hHit_inj (Prod.ext hown h))
            have hloc := hCnext_i0_other_pt (x_s k) hxs_ne
              (by rw [← hown]; exact (hCs_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)
            have hEq_k : (C_next (own k)).disc.core (x_s k) = F_patch.core (x_t k) := by
              rw [hown, hloc.1, ← hown]; exact hOld_eq
            have hev_k : discCoreMap4D (C_next (own k)).disc =ᶠ[𝓝 (x_s k).1] discCoreMap4D (C_s (own k)).disc := by
              rw [hown]; exact hloc.2
            refine ⟨hEq_k, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev_k EventuallyEq.rfl]; exact hOld_sgn
          · refine ⟨by rw [hCnext_other_core (own k) hown (x_s k)]; exact hOld_eq, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient (hCnext_other_ev (own k) hown (x_s k)) EventuallyEq.rfl]
            exact hOld_sgn
        · have hk_eq : k = k₀ := Fin.ext heq
          subst hk_eq
          have hEq_k0 : (C_next i₀).disc.core (x_s k₀) = q_pt := hΦp
          have hEq_map : discCoreMap4D (C_next i₀).disc (x_s k₀).1 = discCoreMap4D F_patch (x_t k₀).1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_k0
          refine ⟨hEq_k0, hF_transv_of_plane (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 (x_t k₀).1 (hxt_open k₀) hEq_map ?_⟩
          have hsrc := fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites (hz_props (x_t k₀)).1.2)
          rw [← p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 hsrc]
          exact hSgn_i0
      · -- All `k ≥ s + 1` still have `F_patch.core (x_t k) ∉ range (C_next i).disc.core`!
        have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hk) (congrArg Fin.val h.symm)
        rcases hmem with ⟨u, huEq⟩
        by_cases hi : i = i₀
        · subst hi
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' S.image := huEq.symm ▸ hF_in_S (x_t k)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            rw [hCnext_core_pt i₀ (x_s k₀), hΦp] at huEq
            exact hk_ne (hxt_inj (congrArg Prod.fst (hF_inj huEq.symm)))
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' S.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k', hk'_own, rfl⟩
              exact (hCs_hits i₀ (x_s k')).mpr ⟨k', hk'_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at huEq
            exact hCs_free k (Nat.le_of_succ_le hk) i₀ ⟨u, huEq⟩
        · rw [hCnext_other_core i hi u] at huEq
          exact hCs_free k (Nat.le_of_succ_le hk) i ⟨u, huEq⟩
  obtain ⟨C', hC'_inj, hC'_pw, hC'_sub, hC'_Zf, hC'_Zc, hC'_ann, hC'_good, _, hC'_hits, hC'_done, _⟩ :=
    hSlideLoop m le_rfl
  -- Choose uniform small positive radii `r_0 : Fin m → ℝ` separating all `x_s k` and keeping `‖x_s k‖ + 6 * r_0 k < 1`!
  have hr0_ex : ∀ k : Fin m, ∃ r : ℝ, 0 < r ∧ ‖(x_s k : Euc 2)‖ + 6 * r < 1 ∧
      ∀ k' : Fin m, k' ≠ k → own k' = own k → 12 * r < ‖(x_s k : Euc 2) - (x_s k' : Euc 2)‖ := by
    intro k
    have hlt1 : ‖(x_s k : Euc 2)‖ < 1 :=
      mem_ball_zero_iff.mp ((hC'_good (own k)).2 (x_s k) ((hC'_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)).1
    let d_fn : {k' : Fin m // k' ≠ k ∧ own k' = own k} → ℝ := fun q => ‖(x_s k : Euc 2) - (x_s q.1 : Euc 2)‖ / 24
    let rads : Finset ℝ := insert ((1 - ‖(x_s k : Euc 2)‖) / 12) (Finset.univ.image d_fn)
    let r : ℝ := rads.min' (Finset.insert_nonempty _ _)
    have hr0 : 0 < r := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · linarith
      · rcases Finset.mem_image.mp hx' with ⟨⟨k', hne, hown⟩, _, rfl⟩
        have hxne : (x_s k : Euc 2) ≠ (x_s k' : Euc 2) := fun h => hne (hHit_inj (Prod.ext hown (Subtype.ext h.symm)))
        exact div_pos (norm_sub_pos_iff.mpr hxne) (by norm_num)
    refine ⟨r, hr0, ?_, fun k' hne hown => ?_⟩
    · have hle : r ≤ (1 - ‖(x_s k : Euc 2)‖) / 12 := Finset.min'_le rads _ (Finset.mem_insert_self _ _)
      linarith
    · have hle : r ≤ d_fn ⟨k', hne, hown⟩ :=
        Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k', hne, hown⟩, Finset.mem_univ _, rfl⟩))
      have hpos : 0 < ‖(x_s k : Euc 2) - (x_s k' : Euc 2)‖ :=
        norm_sub_pos_iff.mpr fun h => hne (hHit_inj (Prod.ext hown (Subtype.ext h.symm)))
      dsimp only [d_fn] at hle; linarith
  choose r_0 hr0_pos hx_in hx_sep using hr0_ex
  let r_min : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then (Finset.univ : Finset (Fin m)).inf' hne r_0 else 1
  have hrmin0 : 0 < r_min := by
    dsimp only [r_min]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun k _ => hr0_pos k
    · exact zero_lt_one
  have hrmin_le (k : Fin m) : r_min ≤ r_0 k := by
    dsimp only [r_min]; have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k, Finset.mem_univ k⟩
    split_ifs; exact Finset.inf'_le (f := r_0) (Finset.mem_univ k)
  refine ⟨C', m, own, x_s, fun k => (x_t k).1, fun _ => r_min, fun k => hxt_open k,
    hC'_inj, hC'_pw, hC'_sub, hC'_Zf, hC'_Zc,
    (fun i => ⟨sO i, hsO_lo i, hsO_hi i, hC'_ann i⟩), fun _ => hrmin0,
    fun k => by linarith [hx_in k, hrmin_le k],
    fun k₁ k₂ hne hown => by linarith [hx_sep k₁ k₂ hne.symm hown.symm, hrmin_le k₁],
    fun k₁ k₂ hEq => hxt_inj (Subtype.ext hEq),
    fun k q => by simpa [Subtype.eta] using hxt_nBg k q,
    fun k => (hC'_done k k.2).1.trans (discCoreMap4D_eq_core F_patch (x_t k)).symm,
    fun k => ?_,
    fun i x hx => (hC'_hits i x).mp hx⟩
  have hEq_map : discCoreMap4D (C' (own k)).disc (x_s k).1 = discCoreMap4D F_patch (x_t k).1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hC'_done k k.2).1
  exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map).mp (hC'_done k k.2).2

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_slide_preserving_annuli
