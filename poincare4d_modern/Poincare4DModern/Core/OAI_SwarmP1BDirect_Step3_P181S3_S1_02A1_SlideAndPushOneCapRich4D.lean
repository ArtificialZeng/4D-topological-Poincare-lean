import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A1_CapGenPosAndRegClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — Rich Step 1 `S_clean` Core Engines (`S1_02A1`)
(`OAI_SwarmP1BDirect_Step3_P181S3_S1_02A1_SlideAndPushOneCapRich4D`)

Provides two clean, modular engines for clearing `S_raw_thin.Δ0` off `cap7_pos` while protecting
BOTH `range (P1.D_pos3 h).disc.core` AND `(P1.slot_r3 h).closedCarrier`:
1. **`s1_02A1_slide_and_clear_r3_avoid_extra`**: upgrades `close3A_slide_and_clear_surface_hits_reg`
   to simultaneously protect a compact `K_extra` hitting `Φ_emb '' S.image` ONLY at
   `Φ_emb (S.parametrization (S.sites.planeInclusion z_extra))` (`z_extra ∈ ball 0 1 ∩ S.sites.remainingPlane (closedDisk 2)`).
2. **`s1_02A1_push_one_cap7_to_r3_rich`**: pushes `C : SmoothCap4D b` off one `cap7_pos` disk `G`
   onto `r₆` (`p1bStep3_clear_outletDisk_crossings_to_stage6`) and all the way down
   `dec.h₂ i₁ i₂ = Tower.attach r₃ h₃` (`p1bStep2_pushDown_tower_to_root`) in TWO calls, fixing
   ANY closed `K_prot` disjoint from `T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₂ i₁ i₂)` and
   `T6.Φ '' (T6.tower.terminalBoundary s).support` — natively protecting BOTH
   `range (P1.D_pos3 h₀).disc.core` AND `(P1.slot_r3 h₀).closedCarrier`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private ft02c2_rem34_sub_chart ft02c2_rem2_sub_rem34 ft02c2_isOpen_rem2
  ft02c2_rem2_disj_torus ft02c2_elim_slid_hits_on_patch from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D

section SlideAndPushRich

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Stage-3 Surface Hit Clearing Protecting One Extra Point-Hit Compact `K_extra` -/

omit [SecondCountableTopology M] in
set_option maxHeartbeats 2400000 in
/-- Upgrades `close3A_slide_and_clear_surface_hits_reg` to also protect a compact `K_extra`
whose intersection with `Φ_emb '' S.image` is the single regular planar point
`Φ_emb (S.parametrization (S.sites.planeInclusion z_extra))`. -/
theorem s1_02A1_slide_and_clear_r3_avoid_extra
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (hGen : P1BStep2GenericCap orient C)
    (hGood : P1BStep2GoodSurfaceHits orient C S Φ_emb)
    {Ω_slide U_dual U_room Z_prot O_bdy K_keep K_extra K_dual_avoid : Set M}
    {z_extra : ℂ}
    (hΩ_open : IsOpen Ω_slide) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_slide)
    (hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hΩ_U : Ω_slide ⊆ U_room) (hUdual_U : U_dual ⊆ U_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_reg : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' S.sites.regularInterior)))
    (hKkeep_cpt : IsCompact K_keep) (hKkeep_Z : K_keep ⊆ Z_prot)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hKex_cpt : IsCompact K_extra)
    (hC_disj_Kex : Disjoint (range C.disc.core) K_extra)
    (hzex_rem2 : z_extra ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2))
    (hzex_mem : Φ_emb (S.parametrization (S.sites.planeInclusion z_extra)) ∈ K_extra)
    (hKex_S_sub : K_extra ∩ Φ_emb '' S.image ⊆
      {Φ_emb (S.parametrization (S.sites.planeInclusion z_extra))})
    (hKkeep_dual : (K_keep ∪ K_extra) ∪ range b.map ⊆ K_dual_avoid)
    {N : ℕ} (hCard : hGood.1.toFinset.card ≤ N)
    (DS : P1BStep3SurfaceDualSpheres orient K_obs S Φ_emb U_dual K_dual_avoid N)
    (hC_disj_dual : ∀ q : Fin N, Disjoint (range C.disc.core)
      (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q)) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range C.disc.core ∪ Ω_slide ∪ U_dual ∧
      P1BStep2GenericCap orient D_out ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient C.disc ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) (Φ_emb '' S.image) ∧
      Disjoint (range D_out.disc.core) (K_keep ∪ K_extra) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  by_cases hZero : hGood.1.toFinset.card = 0
  · refine ⟨C, hC_open_U, subset_union_left.trans subset_union_left, hGen, rfl, EventuallyEq.rfl, ?_,
      hC_disj_Kkeep.union_right hC_disj_Kex⟩
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
    exact absurd (Finset.card_eq_zero.mp hZero ▸ hGood.1.mem_toFinset.mpr huS) (Finset.notMem_empty u)
  -- Step A: Compact seams `K_V q`, `N + 1` guard centers `z_g := Fin.snoc z_end z_extra`, & radius `r_z`.
  have hKV_ex : ∀ q : Fin N, ∃ K_V : Set M, IsCompact K_V ∧ K_V ⊆ DS.V_seam q ∧
      range (DS.b_m q).map ⊆ interior K_V := fun q => by
    have hpt : ∀ x ∈ range (DS.b_m q).map, ∃ Kx : Set M, IsCompact Kx ∧ x ∈ interior Kx ∧ Kx ⊆ DS.V_seam q := fun x hx =>
      exists_compact_subset (DS.V_seam_props q).1 ((DS.V_seam_props q).2.1 hx)
    choose Kx hKx_cpt hKx_int hKx_sub using hpt
    obtain ⟨F, hF_cov⟩ := (isCompact_range (DS.b_m q).isEmbedding.continuous).elim_finite_subcover
      (fun x : range (DS.b_m q).map => interior (Kx x.1 x.2)) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKx_int x hx⟩)
    refine ⟨⋃ x ∈ F, Kx x.1 x.2, F.isCompact_biUnion fun x _ => hKx_cpt x.1 x.2,
      iUnion₂_subset fun x _ => hKx_sub x.1 x.2, fun y hy => ?_⟩
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact interior_mono (subset_biUnion_of_mem hxF) hyx
  choose K_V hKV_cpt hKV_sub hBm_intKV using hKV_ex
  let z_end : Fin N → ℂ := fun q => DS.z_patch ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
  have hzend_inj : Injective z_end := fun q₁ q₂ hEq =>
    DS.x_end_inj (congrArg Subtype.val (DS.z_inj hEq))
  have hzex_ne_end : ∀ q : Fin N, z_extra ≠ z_end q := fun q hEq => by
    let p0 : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let xC : ClosedD2 := ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
    have hM0_eq : Φ_emb (S.parametrization (S.sites.planeInclusion (z_end q))) = (DS.M0 q).disc.framing p0 := by
      rw [← (DS.z_props xC).2, ← discCoreMap4D_eq_core DS.F_patch xC, ← DS.M_hit_eq q]
      exact discCoreMap4D_eq_core (DS.M0 q).disc p0.1
    have hK_av : (DS.M0 q).disc.framing p0 ∈ K_dual_avoid :=
      hKkeep_dual (Or.inl (Or.inr (hM0_eq ▸ hEq ▸ hzex_mem)))
    exact (DS.sp_sub q (Or.inl (Or.inr (mem_range_self p0)))).2 hK_av
  let z_g : Fin (N + 1) → ℂ := Fin.snoc z_end z_extra
  have hzg_inj : Injective z_g := by
    intro a b
    refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hEq
    · rfl
    · simp only [z_g, Fin.snoc_last, Fin.snoc_castSucc] at hEq; exact (hzex_ne_end b' hEq).elim
    · simp only [z_g, Fin.snoc_last, Fin.snoc_castSucc] at hEq; exact (hzex_ne_end a' hEq.symm).elim
    · simp only [z_g, Fin.snoc_castSucc] at hEq; exact congrArg Fin.castSucc (hzend_inj hEq)
  have hzg_rem2 : ∀ j : Fin (N + 1), z_g j ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) :=
    Fin.lastCases (by simpa [z_g] using hzex_rem2) (fun q => by simpa [z_g] using (DS.z_props _).1)
  have hOpenD2_inf : (OpenD2 : Set Euc2).Infinite := by
    have hsub : (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ)]) '' Ioo (0 : ℝ) 1 ⊆ OpenD2 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq ht.1.le]
      exact ht.2
    exact ((Ioo_infinite zero_lt_one).image fun _ _ _ _ h => by
      simpa using congrArg (fun u : Euc2 => u 0) h).mono hsub
  obtain ⟨x_safe, hxsafe_open, hzsafe_ng⟩ :
      ∃ x_s : Euc2, ∃ hx : x_s ∈ OpenD2, ∀ j : Fin (N + 1), DS.z_patch ⟨x_s, ball_subset_closedBall hx⟩ ≠ z_g j := by
    let BadX : Set Euc2 := (fun u : ClosedD2 => u.1) '' (DS.z_patch ⁻¹' range z_g)
    have hBad_fin : BadX.Finite := ((Set.finite_range z_g).preimage DS.z_inj.injOn).image _
    obtain ⟨x_s, hxO, hxnB⟩ := (hOpenD2_inf.sdiff hBad_fin).nonempty
    exact ⟨x_s, hxO, fun j hEq => hxnB ⟨⟨x_s, ball_subset_closedBall hxO⟩, ⟨j, hEq.symm⟩, rfl⟩⟩
  let z_safe : ℂ := DS.z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  let hits_z : Set ℂ := {z ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) |
      Φ_emb (S.parametrization (S.sites.planeInclusion z)) ∈ range C.disc.core}
  have hhitsz_fin : hits_z.Finite := by
    have hψ_inj : InjOn (fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z)))
        (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) := fun a ha b hb hEq => by
      have has := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites ha.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp ha.1).le)
      have hbs := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hb.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hb.1).le)
      exact S.sites.diffeoOn_planeInclusion.injOn (ft02c2_rem34_sub_chart S.sites ha.2)
        (ft02c2_rem34_sub_chart S.sites hb.2)
        (S.embeddingOn_parametrization.injOn has hbs (hΦ_inj (hImg_sub (mem_image_of_mem _ has))
          (hImg_sub (mem_image_of_mem _ hbs)) hEq))
    refine Set.Finite.of_finite_image ((hGood.1.image C.disc.core).subset ?_) (hψ_inj.mono fun _ h => h.1)
    rintro _ ⟨z, ⟨hz1, ⟨u, hu⟩⟩, rfl⟩
    have has := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz1.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz1.1).le)
    exact ⟨u, by change C.disc.core u ∈ Φ_emb '' S.image; rw [hu]; exact mem_image_of_mem _ (mem_image_of_mem _ has), hu⟩
  have hzg_nhit : ∀ j : Fin (N + 1), z_g j ∉ hits_z :=
    Fin.lastCases
      (fun hmem => by
        simp only [z_g, Fin.snoc_last] at hmem
        exact disjoint_left.mp hC_disj_Kex hmem.2 hzex_mem)
      (fun q hmem => by
        simp only [z_g, Fin.snoc_castSucc] at hmem
        let p0 : StandardHandle := (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let xC : ClosedD2 := ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
        have hEq : Φ_emb (S.parametrization (S.sites.planeInclusion (z_end q))) = (DS.M0 q).disc.framing p0 := by
          rw [← (DS.z_props xC).2, ← discCoreMap4D_eq_core DS.F_patch xC, ← DS.M_hit_eq q]
          exact discCoreMap4D_eq_core (DS.M0 q).disc p0.1
        exact disjoint_left.mp (hC_disj_dual q) hmem.2 (Or.inl (Or.inr (hEq ▸ mem_range_self p0))))
  have hrz_ex : ∃ r_z : ℝ, 0 < r_z ∧
      (∀ j : Fin (N + 1), closedBall (z_g j) r_z ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)) ∧
      (Pairwise fun j₁ j₂ : Fin (N + 1) => Disjoint (closedBall (z_g j₁) r_z) (closedBall (z_g j₂) r_z)) ∧
      (∀ j : Fin (N + 1), Disjoint (closedBall (z_g j) r_z) hits_z) ∧
      (∀ j : Fin (N + 1), z_safe ∉ closedBall (z_g j) r_z) := by
    have hopen_r2 : IsOpen (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)) :=
      isOpen_ball.inter (ft02c2_isOpen_rem2 S.sites)
    have hper : ∀ j : Fin (N + 1), ∃ rj : ℝ, 0 < rj ∧
        closedBall (z_g j) rj ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
        Disjoint (closedBall (z_g j) rj) hits_z ∧
        z_safe ∉ closedBall (z_g j) rj ∧
        ∀ j' : Fin (N + 1), j' ≠ j → 2 * rj < dist (z_g j) (z_g j') := fun j => by
      let K_forb : Set ℂ := hits_z ∪ {z_safe} ∪ (fun j' : {j' : Fin (N + 1) // j' ≠ j} => z_g j'.1) '' univ
      have hKf_cl : IsClosed K_forb := ((hhitsz_fin.union (finite_singleton _)).union
        (Set.finite_univ.image _)).isClosed
      have hj_in : z_g j ∈ (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)) ∩ K_forbᶜ := by
        refine ⟨hzg_rem2 j, ?_⟩
        rintro ((hh | hs) | ⟨⟨j', hne⟩, -, hEq⟩)
        · exact hzg_nhit j hh
        · exact hzsafe_ng j hs.symm
        · exact hne (hzg_inj hEq)
      obtain ⟨ε_j, hεj_pos, hBε⟩ := Metric.isOpen_iff.mp (hopen_r2.inter hKf_cl.isOpen_compl) (z_g j) hj_in
      refine ⟨ε_j / 4, by positivity,
        (closedBall_subset_ball (by linarith)).trans (hBε.trans inter_subset_left),
        disjoint_left.mpr fun z hz hhit => (hBε (closedBall_subset_ball (by linarith) hz)).2 (Or.inl (Or.inl hhit)),
        fun hs => (hBε (closedBall_subset_ball (by linarith) hs)).2 (Or.inl (Or.inr rfl)),
        fun j' hne => ?_⟩
      by_contra hle; push Not at hle
      exact (hBε (by rw [mem_ball, dist_comm]; linarith)).2 (Or.inr ⟨⟨j', hne⟩, trivial, rfl⟩)
    choose rj hrj_pos hrj_r2 hrj_hit hrj_safe hrj_sep using hper
    let rads : Finset ℝ := insert 1 (Finset.univ.image rj)
    let r_z : ℝ := rads.min' (Finset.insert_nonempty _ _)
    have hrz_pos : 0 < r_z := by
      rw [Finset.lt_min'_iff]; intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zero_lt_one
      · rcases Finset.mem_image.mp hr' with ⟨j, _, rfl⟩; exact hrj_pos j
    have hrz_le (j : Fin (N + 1)) : r_z ≤ rj j :=
      Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    refine ⟨r_z, hrz_pos, fun j => (closedBall_subset_closedBall (hrz_le j)).trans (hrj_r2 j),
      fun j₁ j₂ hne => disjoint_left.mpr fun z hz1 hz2 => ?_,
      fun j => (hrj_hit j).mono_left (closedBall_subset_closedBall (hrz_le j)),
      fun j h => hrj_safe j (closedBall_subset_closedBall (hrz_le j) h)⟩
    have hd : dist (z_g j₁) (z_g j₂) ≤ 2 * r_z := by
      calc dist (z_g j₁) (z_g j₂) ≤ dist (z_g j₁) z + dist z (z_g j₂) := dist_triangle _ _ _
        _ = dist z (z_g j₁) + dist z (z_g j₂) := by rw [dist_comm (z_g j₁) z]
        _ ≤ r_z + r_z := add_le_add (mem_closedBall.mp hz1) (mem_closedBall.mp hz2)
        _ = 2 * r_z := by ring
    linarith only [hrj_sep j₁ j₂ hne.symm, hrz_le j₁, hd]
  obtain ⟨r_z, hrz_pos, hB_rem2, hB_pw, hB_disj_hits, hB_nsafe⟩ := hrz_ex
  have hB_rem34 (j : Fin (N + 1)) : closedBall (z_g j) r_z ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) :=
    (hB_rem2 j).trans (inter_subset_inter_right _ (ft02c2_rem2_sub_rem34 S.sites))
  -- Step A.3: Thin each `DS.M0 q` into `ball (z_end q) r_z`.
  have hM1_ex : ∀ q : Fin N, ∃ M1 : SmoothCap4D (DS.b_m q),
      range M1.disc.framing ⊆ range (DS.M0 q).disc.framing ∧
      M1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (DS.M0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, M1.disc.core u = (DS.M0 q).disc.core u) ∧
      (∀ u : Euc2, discCoreMap4D M1.disc u = discCoreMap4D (DS.M0 q).disc u) ∧
      Injective M1.disc.framing ∧
      (∀ p : StandardHandle, 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
        M1.disc.framing p ∈ (DS.M0 q).disc.framing '' {p' : StandardHandle | 2 / 3 ≤ ‖(p'.1 : Euc2)‖}) ∧
      range M1.disc.framing ∩ Φ_emb '' S.image ⊆
        Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' ball (z_end q) r_z)) := fun q => by
    let U_b : Set ℂ := ball (z_end q) r_z
    have hUb_sub_src : U_b ⊆ S.sites.planeChartSource := fun z hz =>
      ft02c2_rem34_sub_chart S.sites (by
        have := hB_rem34 q.castSucc (ball_subset_closedBall (by simpa [z_g, U_b] using hz))
        exact this.2)
    have hUb_open_surf : IsOpen (S.sites.planeInclusion '' U_b) :=
      (S.sites.diffeoOn_planeInclusion.mono hUb_sub_src).image isOpen_ball
    let K_Srem : Set M := Φ_emb '' (S.parametrization '' (S.sites.surface \ S.sites.planeInclusion '' U_b))
    have hKSrem_cpt : IsCompact K_Srem :=
      ((S.sites.isCompact_surface.diff hUb_open_surf).image_of_continuousOn
        (S.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
        (hΦ_cd.continuousOn.mono ((image_mono sdiff_subset).trans hImg_sub))
    let V_g : Set M := K_Sremᶜ
    have hCore_Vg : range (DS.M0 q).disc.core ⊆ V_g := by
      rintro _ ⟨w, rfl⟩ ⟨_, ⟨a, ⟨ha_s, ha_nu⟩, rfl⟩, hEq⟩
      have hw0 : (w : Euc2) = 0 := DS.M_core_S_only q w (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
      let xC : ClosedD2 := ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
      have hM0_pt : (DS.M0 q).disc.core w = Φ_emb (S.parametrization (S.sites.planeInclusion (z_end q))) := by
        rw [← discCoreMap4D_eq_core (DS.M0 q).disc w, hw0, DS.M_hit_eq q,
          discCoreMap4D_eq_core DS.F_patch xC, (DS.z_props xC).2]
      have hz_s : S.sites.planeInclusion (z_end q) ∈ S.sites.surface :=
        (S.sites.planeInclusion_mem_surface_iff (hUb_sub_src (mem_ball_self hrz_pos))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (DS.z_props xC).1.1).le)
      have ha_eq := S.embeddingOn_parametrization.injOn ha_s hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ ha_s)) (hImg_sub (mem_image_of_mem _ hz_s)) (hEq.trans hM0_pt))
      exact ha_nu ⟨z_end q, mem_ball_self hrz_pos, ha_eq.symm⟩
    have hBdy_Vg : range (DS.b_m q).map ⊆ V_g := fun y hy hK =>
      disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr ((DS.V_seam_props q).2.1 hy))
        (by rcases hK with ⟨_, ⟨a, ⟨ha_s, _⟩, rfl⟩, rfl⟩; exact mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    obtain ⟨M1, hM1_Vg, hM1_sub, hM1_open, hM1_core, hM1_cm, hM1_inj, hM1_col⟩ :=
      p1bStep3_thinNormal_into_open_of_core_and_bdy (DS.M0 q) hKSrem_cpt.isClosed.isOpen_compl hCore_Vg hBdy_Vg
    refine ⟨M1, hM1_sub, hM1_open, hM1_core, hM1_cm, hM1_inj (DS.M0_inj q), hM1_col, ?_⟩
    rintro y ⟨hyM, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
    by_contra hnot
    refine hM1_Vg hyM ⟨_, ⟨a, ⟨ha_s, fun ⟨z, hz, hzEq⟩ => hnot ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, by rw [hzEq]⟩⟩, rfl⟩, rfl⟩
  choose M1 hM1_sub hM1_open hM1_core hM1_cm hM1_inj hM1_col hM1_S_loc using hM1_ex
  let K_dual : Set M := (⋃ q : Fin N, (range (DS.Δ0 q).disc.framing ∪ range (M1 q).disc.framing ∪ K_V q)) ∪ K_extra
  have hKdual_cpt : IsCompact K_dual :=
    (isCompact_iUnion fun q => ((isCompact_range (DS.Δ0 q).disc.framing.continuous).union
      (isCompact_range (M1 q).disc.framing.continuous)).union (hKV_cpt q)).union hKex_cpt
  have hC_disj_Kdual : Disjoint (range C.disc.core) K_dual :=
    (disjoint_iUnion_right.mpr fun q => (hC_disj_dual q).mono_right
      (union_subset (union_subset (subset_union_left.trans subset_union_left)
        ((hM1_sub q).trans (subset_union_right.trans subset_union_left)))
        ((hKV_sub q).trans subset_union_right))).union_right hC_disj_Kex
  have hKdual_S_loc : K_dual ∩ Φ_emb '' S.image ⊆
      ⋃ j : Fin (N + 1), Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' ball (z_g j) r_z)) := by
    rintro y ⟨hyD | hyEx, hyS⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hyD
      rcases hq with (hΔ | hM) | hV
      · exact (disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inl hΔ) hyS).elim
      · exact mem_iUnion.mpr ⟨q.castSucc, by simpa [z_g] using hM1_S_loc q ⟨hM, hyS⟩⟩
      · exact (disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr (hKV_sub q hV)) hyS).elim
    · have hyEq : y = Φ_emb (S.parametrization (S.sites.planeInclusion z_extra)) := hKex_S_sub ⟨hyEx, hyS⟩
      exact mem_iUnion.mpr ⟨Fin.last N, by rw [hyEq]; simp only [z_g, Fin.snoc_last]; exact ⟨_, ⟨_, ⟨z_extra, mem_ball_self hrz_pos, rfl⟩, rfl⟩, rfl⟩⟩
  -- Step B: Enumerate `n ≤ N` hits and choose target points `x_t i ∈ OpenD2` avoiding all `N + 1` guard balls.
  let n : ℕ := hGood.1.toFinset.card
  have hn_le : n ≤ N := hCard
  let eHits : Fin n ≃ hGood.1.toFinset := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let y_hit : Fin n → ClosedD2 := fun i => (eHits i).1
  have hyhit_inj : Injective y_hit := fun i₁ i₂ hEq => eHits.injective (Subtype.ext hEq)
  have hyhit_mem : ∀ i : Fin n, C.disc.core (y_hit i) ∈ Φ_emb '' S.image := fun i =>
    hGood.1.mem_toFinset.mp (eHits i).2
  have hxt_ex : ∃ x_t : Fin n → ClosedD2,
      Injective x_t ∧
      (∀ i : Fin n, (x_t i : Euc2) ∈ OpenD2) ∧
      (∀ i : Fin n, ∀ j : Fin (N + 1), DS.z_patch (x_t i) ∉ closedBall (z_g j) r_z) ∧
      (∀ i : Fin n, DS.F_patch.core (x_t i) ∉ range C.disc.core) := by
    let B_cl : Set ℂ := ⋃ j : Fin (N + 1), closedBall (z_g j) r_z
    have hBcl_cl : IsClosed B_cl := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hxs_in : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ∈
        {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_clᶜ := by
      refine ⟨hxsafe_open, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨j, hj⟩; exact hB_nsafe j hj
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_clᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (hBcl_cl.isOpen_compl.preimage DS.z_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ hxs_in
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let g_l : Ioo (0 : ℝ) r_l → ClosedD2 := fun t => ⟨x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
          calc ‖x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]‖
              ≤ ‖x_safe‖ + t.1 * 1 := by
                simpa [norm_smul, Real.norm_of_nonneg t.2.1.le, hn1] using norm_add_le x_safe (t.1 • WithLp.toLp 2 ![(1 : ℝ), 0])
            _ ≤ 1 := by have := min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2); linarith [t.2.2, mem_ball_zero_iff.mp hxsafe_open])⟩
      have hgl_inj : Injective g_l := fun _ _ hEq => Subtype.ext (by
        have h1 := congrArg (fun u : ClosedD2 => (u.1 - x_safe) 0) hEq; simpa [g_l] using h1)
      have hgl_sub : range g_l ⊆ S_pts := by
        rintro _ ⟨t, rfl⟩
        change dist (x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) x_safe < δ_s
        have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, hn1, mul_one]
        exact t.2.2.trans_le ((min_le_left _ _).trans (by linarith))
      have _ : Infinite (Ioo (0 : ℝ) r_l) := (Ioo_infinite hrl_pos).to_subtype
      exact (Set.infinite_range_of_injective hgl_inj).mono hgl_sub
    let Bad_u : Set ClosedD2 := DS.F_patch.core ⁻¹' (range C.disc.core ∩ Φ_emb '' S.image)
    have hBad_fin : Bad_u.Finite := by
      have hFc_inj : Injective DS.F_patch.core := fun _ _ hEq => (Prod.mk.inj (DS.F_inj hEq)).1
      exact (hGood.1.image C.disc.core |>.subset (by rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hFc_inj.injOn
    obtain ⟨T_fin, hT_sub, hT_card⟩ := (hSpts_inf.sdiff hBad_fin).exists_subset_card_eq n
    let eT : Fin n ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    refine ⟨fun i => (eT i).1, fun _ _ hEq => eT.injective (Subtype.ext hEq),
      fun i => (hBδs (hT_sub (eT i).2).1).1,
      fun i j hmem => (hBδs (hT_sub (eT i).2).1).2 (mem_iUnion.mpr ⟨j, hmem⟩),
      fun i hCmem => (hT_sub (eT i).2).2 ⟨hCmem, by
        rw [(DS.z_props _).2]; have hz := (DS.z_props (eT i).1).1
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2))).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))⟩⟩
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nB, hxt_nC⟩ := hxt_ex
  -- Step C: `Z_sl := Z_prot ∪ K_dual` avoids plane outside `⋃ j : Fin (N + 1), closedBall (z_g j) r_z` & all tori!
  let Z_sl : Set M := Z_prot ∪ K_dual
  have hZsl_disj_pl : Disjoint (closure Z_sl)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ j : Fin (N + 1), closedBall (z_g j) r_z)))) := by
    rw [closure_union, hKdual_cpt.isClosed.closure_eq, disjoint_union_left]
    refine ⟨hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩, rfl⟩
      have hsrc := ft02c2_rem34_sub_chart S.sites hz.2
      exact mem_image_of_mem _ (mem_image_of_mem _
        ⟨(S.sites.planeInclusion_mem_interior_iff hsrc).mpr (mem_ball_zero_iff.mp hz.1),
         S.sites.planeInclusion_not_mem_axisCircles hsrc⟩)), ?_⟩
    rw [disjoint_left]; rintro y hyD ⟨_, ⟨_, ⟨z, ⟨hz, hznB⟩, rfl⟩, rfl⟩, rfl⟩
    have hyS : Φ_emb (S.parametrization (S.sites.planeInclusion z)) ∈ Φ_emb '' S.image :=
      mem_image_of_mem _ (mem_image_of_mem _
        ((S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
    obtain ⟨j, _, ⟨_, ⟨z', hz'B, rfl⟩, rfl⟩, hEq⟩ := mem_iUnion.mp (hKdual_S_loc ⟨hyD, hyS⟩)
    have hz'_s := (S.sites.planeInclusion_mem_surface_iff
      (ft02c2_rem34_sub_chart S.sites (hB_rem34 j (ball_subset_closedBall hz'B)).2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hB_rem2 j (ball_subset_closedBall hz'B)).1).le)
    have hz_s := (S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites hz.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hzz' := S.sites.diffeoOn_planeInclusion.injOn
      (ft02c2_rem34_sub_chart S.sites (hB_rem34 j (ball_subset_closedBall hz'B)).2)
      (ft02c2_rem34_sub_chart S.sites hz.2)
      (S.embeddingOn_parametrization.injOn hz'_s hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ hz'_s)) (hImg_sub (mem_image_of_mem _ hz_s)) hEq))
    exact hznB (mem_iUnion.mpr ⟨j, hzz' ▸ ball_subset_closedBall hz'B⟩)
  have hZsl_disj_tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z_sl)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := fun p hp => by
    rw [closure_union, hKdual_cpt.isClosed.closure_eq, disjoint_union_left]
    have hD_src : ∀ w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        torusParam w ∈ torusChartSource := fun w hw ⟨a, ha, hEq⟩ => hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num)))) hw.1 hEq⟩
    refine ⟨hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have hax : torusParam w ∉ axes := by
        have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
      exact mem_image_of_mem _ (mem_image_of_mem _
        ((S.sites.torusInclusion_regularInterior hp (hD_src w hw)).mpr hax))), ?_⟩
    rw [disjoint_left]; rintro y hyD ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hyS : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w))) ∈ Φ_emb '' S.image :=
      mem_image_of_mem _ (mem_image_of_mem _ (S.sites.torusInclusion_mem_surface hp (hD_src w hw)))
    obtain ⟨j, _, ⟨_, ⟨z', hz'B, rfl⟩, rfl⟩, hEq⟩ := mem_iUnion.mp (hKdual_S_loc ⟨hyD, hyS⟩)
    have hz'_r2 := hB_rem2 j (ball_subset_closedBall hz'B)
    have hz'_s := (S.sites.planeInclusion_mem_surface_iff
      (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz'_r2.2))).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz'_r2.1).le)
    have hwt_s := S.sites.torusInclusion_mem_surface hp (hD_src w hw)
    exact ft02c2_rem2_disj_torus S.sites hz'_r2.2 hp hw
      (S.embeddingOn_parametrization.injOn hz'_s hwt_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ hz'_s)) (hImg_sub (mem_image_of_mem _ hwt_s)) hEq))
  -- Step D: Slide all `n` hits onto `x_t i` on `DS.F_patch`.
  have hSlideLoop : ∀ k : ℕ, k ≤ n →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        (∀ x ∉ Ω_slide, Φ_k x = x) ∧
        (∀ x ∈ Z_sl, Φ_k x = x) ∧
        range C_k.disc.framing = Φ_k '' range C.disc.framing ∧
        range C_k.disc.framing ⊆ range C.disc.framing ∪ Ω_slide ∧
        range C_k.disc.core = Φ_k '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_k ∧
        discSelfInterSignSum orient C_k.disc = discSelfInterSignSum orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits orient C_k S Φ_emb ∧
        {u : ClosedD2 | C_k.disc.core u ∈ Φ_emb '' S.image} = {u : ClosedD2 | C.disc.core u ∈ Φ_emb '' S.image} ∧
        (∀ i : Fin n, i.1 < k → C_k.disc.core (y_hit i) = DS.F_patch.core (x_t i)) ∧
        (∀ i : Fin n, k ≤ i.1 → C_k.disc.core (y_hit i) = C.disc.core (y_hit i)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C, fun _ _ => rfl, fun _ _ => rfl,
        by change range C.disc.framing = id '' range C.disc.framing; simp, subset_union_left,
        by change range C.disc.core = id '' range C.disc.core; simp, fun _ => rfl,
        hGen, rfl, EventuallyEq.rfl, hGood, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, hΦk_out, hΦk_Z, hFrk, hFrk_s, hCok, hCok_pt, hGenk, hsik, hgk, hGoodk, hSetk,
          hDonek, hRemk⟩ := ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ Φ_emb '' S.image := by
        rw [hRemk idx le_rfl]; exact hyhit_mem idx
      obtain ⟨hy_open, hy_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
      let q_tgt : M := DS.F_patch.core (x_t idx)
      let z_tgt : ℂ := DS.z_patch (x_t idx)
      have hqtgt_eq : q_tgt = Φ_emb (S.parametrization (S.sites.planeInclusion z_tgt)) := (DS.z_props (x_t idx)).2
      let X_forb : Set M := (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
      have hXf_fin : X_forb.Finite := (hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hp_nX : Φ_emb (S.parametrization x₀) ∉ X_forb := fun h => h.2 hx₀_eq
      have hq_nX : q_tgt ∉ X_forb := by
        rintro ⟨⟨⟨u, huEq⟩, huS⟩, _⟩
        have hu_mem : u ∈ hGood.1.toFinset := by
          rw [hGood.1.mem_toFinset]
          change u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_emb '' S.image}
          rw [← hSetk]; change C_k.disc.core u ∈ Φ_emb '' S.image; rw [huEq]; exact huS
        let j : Fin n := eHits.symm ⟨u, hu_mem⟩
        have hj_u : y_hit j = u := congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)
        have hqt_u : C_k.disc.core (y_hit j) = q_tgt := hj_u ▸ huEq
        by_cases hjk : j.1 < k
        · rw [hDonek j hjk] at hqt_u
          exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj (Prod.mk.inj (DS.F_inj hqt_u)).1))
        · rw [hRemk j (not_lt.mp hjk)] at hqt_u; exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hStep : ∃ (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b) (O_X : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          (∀ x ∉ Ω_slide, Φ_s x = x) ∧ (∀ x ∈ Z_sl, Φ_s x = x) ∧ (∀ x ∈ O_X, Φ_s x = x) ∧
          Φ_s (Φ_emb (S.parametrization x₀)) = q_tgt ∧
          range C_s.disc.framing = Φ_s '' range C_k.disc.framing ∧
          range C_s.disc.framing ⊆ range C_k.disc.framing ∪ Ω_slide ∧
          range C_s.disc.core = Φ_s '' range C_k.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_k.disc u)) ∧
          range C_s.disc.core ∩ Φ_emb '' S.image = ((range C_k.disc.core ∩ Φ_emb '' S.image) \ {Φ_emb (S.parametrization x₀)}) ∪ {q_tgt} ∧
          P1BStep2GenericCap orient C_s ∧
          discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C_k.disc ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = Φ_emb (S.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C_s.disc) u₀ (S.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)),
            S.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, rfl⟩ := hpl
          have hz₀_nB : ∀ j : Fin (N + 1), z₀ ∉ closedBall (z_g j) r_z := fun j hm =>
            disjoint_left.mp (hB_disj_hits j) hm ⟨⟨hz₀_b, hz₀_r⟩, ⟨y_hit idx, (hx₀_eq.trans (hRemk idx le_rfl)).symm⟩⟩
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hFrs_s, hCos, hCos_pt,
              hHits, hGens, hsis, hgs, hsgns⟩ :=
            p1bStep3_slide_plane_avoiding_balls orient C_k S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrz_pos hB_rem34 hB_pw hz₀_b (DS.z_props (x_t idx)).1.1 hz₀_r
              (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2) hz₀_nB (hxt_nB idx)
              hΩ_open hImg_Ω hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              hXf_fin hZsl_disj_pl (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hx₀_eq ▸ Subset.rfl) hp_nX (hqtgt_eq ▸ hq_nX) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hqtgt_eq.symm ▸ hΦsp,
            hFrs, hFrs_s, hCos, hCos_pt, hqtgt_eq.symm ▸ hHits, hGens, hsis, hgs, hsgns⟩
        · have htor : ∃ p ∈ S.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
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
              obtain ⟨w₀, hw₀, rfl⟩ := (puncturedTorus_openUnitSquare.symm ▸ ⟨ht, ht_nax⟩ : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk))
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, rfl⟩ := htor
          have hOpenSq_conv : Convex ℝ openUnitSquare := by
            intro x hx y hy a b ha hb hab
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hx hy ⊢
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [min_le_left x.re y.re, min_le_right x.re y.re,
              lt_min hx.1.1 hy.1.1, le_max_left x.re y.re, le_max_right x.re y.re, max_lt hx.1.2 hy.1.2,
              min_le_left x.im y.im, min_le_right x.im y.im, lt_min hx.2.1 hy.2.1,
              le_max_left x.im y.im, le_max_right x.im y.im, max_lt hx.2.2 hy.2.2]
          have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
            rintro _ ⟨θ, hθ, rfl⟩
            exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
          have hpq_ne : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ≠ q_tgt := fun hEq => by
            have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ hx₀_reg.1.1))
              (hImg_sub (mem_image_of_mem _ ((S.sites.planeInclusion_mem_surface_iff
                (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (DS.z_props (x_t idx)).1.1).le))))
              (hEq.trans hqtgt_eq)
            have h2 := S.embeddingOn_parametrization.injOn hx₀_reg.1.1
              ((S.sites.planeInclusion_mem_surface_iff
                (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (DS.z_props (x_t idx)).1.1).le)) h1
            have hw₀_nh : w₀ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) :=
              ⟨hw₀.1, fun ⟨a, ha, haEq⟩ => hw₀.2 ⟨a, mem_ball_zero_iff.mpr (by linarith [closedDisk_mem.mp ha]), haEq⟩⟩
            exact ft02c2_rem2_disj_torus S.sites (DS.z_props (x_t idx)).1.2 hp hw₀_nh h2.symm
          obtain ⟨θ₀, Φ₁, C₁, O_X1, hθ₀_unit, hmid_nX1, hOX1_o, hX1_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁p,
              hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam orient C_k S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              hΩ_open hImg_Ω hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              (hXf_fin.union (finite_singleton q_tgt)) (hZsl_disj_tor p hp)
              (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩) (hx₀_eq ▸ subset_union_left)
              (fun h => h.elim hp_nX hpq_ne) hGenk.dp_open hGenk.transverse hGenk.no_triple
          have hdp_fin₁ : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2}.Finite := by
            refine hGenk.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
            have hpt (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_k.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_k.disc u]
            rw [hpt q.1, hpt q.2] at hEq; exact Φ₁.injective hEq
          let z_mid : ℂ := p.parametrize θ₀
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (S.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_unit)))
          have hzmid_r : z_mid ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := S.sites.circle_mem_puncturedDisk hp hθ₀_unit
            rw [S.sites.remainingPlane_iff]; intro q hq hm
            linarith [S.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nB : ∀ j : Fin (N + 1), z_mid ∉ closedBall (z_g j) r_z := fun j hm =>
            S.sites.remainingPlane_iff.mp (hB_rem2 j hm).2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_unit]; norm_num))
          let mid_pt : M := Φ_emb (S.parametrization (S.sites.planeInclusion z_mid))
          have hOther₁ : (range C₁.disc.core ∩ Φ_emb '' S.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · change y ∈ (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
              rw [← hx₀_eq]; exact hy
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, hsi₂, hgerm₂, hsign₂⟩ :=
            p1bStep3_slide_plane_avoiding_balls orient C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrz_pos hB_rem34 hB_pw hzmid_b (DS.z_props (x_t idx)).1.1 hzmid_r
              (ft02c2_rem2_sub_rem34 S.sites (DS.z_props (x_t idx)).1.2) hzmid_nB (hxt_nB idx)
              hΩ_open hImg_Ω hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
              hXf_fin hZsl_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hqtgt_eq ▸ hq_nX) ⟨hdp₁, htr₁, hnt₁, hdp_fin₁⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX_OX2,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            by change Φ₂ (Φ₁ _) = q_tgt; rw [hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            hFr₂_s.trans (union_subset hFr₁_s subset_union_right),
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, ← hqtgt_eq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (by
                  change mid_pt ∈ (range C_k.disc.core ∩ Φ_emb '' S.image) \ {C_k.disc.core (y_hit idx)}
                  dsimp only [mid_pt]; rw [← hx₀_eq, ← h]; exact ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = mid_pt := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
            exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀)
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hFrs_s, hCos, hCos_pt,
          hHits, hGens, hsis, hgs, hsgns⟩ := hStep
      have hCore_s (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ Φ_emb '' S.image} =
          {u : ClosedD2 | C_k.disc.core u ∈ Φ_emb '' S.image} := by
        ext u; simp only [Set.mem_ofPred_eq]
        constructor
        · intro huS
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ Φ_emb '' S.image := ⟨mem_range_self u, huS⟩
          rw [hHits] at hmem
          rcases hmem with ⟨⟨hCk, hS⟩, hne⟩ | hEq
          · have hfix := hΦs_OX _ (hX_OX ⟨⟨hCk, hS⟩, hx₀_eq ▸ hne⟩)
            exact (Φ_s.injective ((hCore_s u).symm.trans hfix.symm)).symm ▸ hS
          · exact (Φ_s.injective ((hCore_s u).symm.trans (hEq.trans hΦsp.symm))).symm ▸ (hx₀_eq ▸ hC_idx_S)
        · intro huS
          by_cases hu_eq : u = y_hit idx
          · subst hu_eq; rw [hCore_s, ← hx₀_eq, hΦsp, hqtgt_eq]
            have hz := (DS.z_props (x_t idx)).1
            exact mem_image_of_mem _ (mem_image_of_mem _
              ((S.sites.planeInclusion_mem_surface_iff (ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
          · have hne : C_k.disc.core u ≠ Φ_emb (S.parametrization x₀) := fun h => hu_eq (hy_uniq u (h.trans hx₀_eq))
            rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self u, huS⟩, hx₀_eq ▸ hne⟩)]; exact huS
      have hGood_s : P1BStep2GoodSurfaceHits orient C_s S Φ_emb := by
        refine ⟨hSet_s.symm ▸ hGoodk.1, fun u huS => ?_⟩
        have huSk : C_k.disc.core u ∈ Φ_emb '' S.image := by
          change u ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [← hSet_s]; exact huS
        obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGoodk.2 u huSk
        have hu_uniq_s : ∀ v : ClosedD2, C_s.disc.core v = C_s.disc.core u → v = u := fun v hv =>
          hu_uniq v (Φ_s.injective ((hCore_s v).symm.trans (hv.trans (hCore_s u))))
        by_cases hu_eq : u = y_hit idx
        · subst hu_eq
          have hz := (DS.z_props (x_t idx)).1
          have hz_src := ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2)
          refine ⟨hu_open, hu_uniq_s, S.sites.planeInclusion z_tgt,
            ⟨(S.sites.planeInclusion_mem_interior_iff hz_src).mpr (mem_ball_zero_iff.mp hz.1),
             S.sites.planeInclusion_not_mem_axisCircles hz_src⟩,
            hqtgt_eq.symm.trans (hΦsp.symm.trans (by rw [hx₀_eq, hCore_s])), ?_⟩
          rw [hsgns (y_hit idx).1 (y_hit idx).2 (by rw [discCoreMap4D_eq_core C_k.disc, hx₀_eq])]; exact hx₀_sign
        · have hne : C_k.disc.core u ≠ C_k.disc.core (y_hit idx) := fun h => hu_eq (hy_uniq u h)
          have hmemO : C_k.disc.core u ∈ O_X := hX_OX ⟨⟨mem_range_self u, huSk⟩, hne⟩
          have hfix : C_s.disc.core u = C_k.disc.core u := (hCore_s u).trans (hΦs_OX _ hmemO)
          have hev : discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := by
            have hcont : ContinuousAt (discCoreMap4D C_k.disc) u.1 :=
              (C_k.disc.contMDiff_extMap.continuous.comp
                (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt
            filter_upwards [hcont.eventually (hOX_o.mem_nhds (discCoreMap4D_eq_core C_k.disc u ▸ hmemO))] with v hv
            rw [hCos_pt v, hΦs_OX _ hv]
          refine ⟨hu_open, hu_uniq_s, xu, hxu_reg, hxu_eq.trans hfix.symm, ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb _ hev]; exact hxu_sign
      refine ⟨Φ_k.trans Φ_s, C_s,
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        by rw [hFrs, hFrk, ← image_comp]; rfl,
        hFrs_s.trans (union_subset hFrk_s subset_union_right),
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hsis.trans hsik, hgs.trans hgk, hGood_s, hSet_s.trans hSetk, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.1 < k
        · have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
            (Nat.ne_of_lt hik) (congrArg Fin.val (hyhit_inj (hy_uniq (y_hit i) h)))
          have hiS : C_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
            change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [hSetk]; exact hyhit_mem i
          rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hDonek i hik]
        · have hi_eq : i = idx := Fin.ext (show i.1 = k by omega)
          subst hi_eq; rw [hCore_s, ← hx₀_eq, hΦsp]
      · intro i hi
        have hne_i : i ≠ idx := fun h => by have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
        have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
          hne_i (hyhit_inj (hy_uniq (y_hit i) h))
        have hiS : C_k.disc.core (y_hit i) ∈ Φ_emb '' S.image := by
          change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ Φ_emb '' S.image}; rw [hSetk]; exact hyhit_mem i
        rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hRemk i (Nat.le_of_succ_le hi)]
  obtain ⟨Φ_sl, C_sl, hΦsl_out, hΦsl_Z, hFrsl, _, hCosl, hCosl_pt, hGensl, hsisl, hgsl, hGoodsl,
      hSetsl, hDonesl, _⟩ := hSlideLoop n le_rfl
  have hCsl_open_U : C_sl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hΩ : C_sl.disc.framing p ∈ Ω_slide
    · exact hΩ_U hΩ
    · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hFrsl ▸ mem_range_self p
      by_cases hqΩ : C.disc.framing q ∈ Ω_slide
      · exfalso; apply hΩ
        by_contra hnot
        have h1 := Φ_sl.injective (hΦsl_out (Φ_sl (C.disc.framing q)) (hq.symm ▸ hnot))
        exact (hq.symm ▸ hnot) (h1.symm ▸ hqΩ)
      · have hfix' : C_sl.disc.framing p = C.disc.framing q := hq.symm.trans (hΦsl_out _ hqΩ)
        by_cases hqo : (q.1 : Euc2) ∈ OpenD2
        · rw [hfix']; exact hC_open_U ⟨q, hqo, rfl⟩
        · exfalso
          have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
          exact disjoint_left.mp C_sl.open_disj_bdy ⟨p, hp, rfl⟩
            (hfix'.symm ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hCsl_core_sub : range C_sl.disc.core ⊆ range C.disc.core ∪ Ω_slide := by
    rintro y ⟨u, rfl⟩
    have hpt : C_sl.disc.core u = Φ_sl (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C_sl.disc u, hCosl_pt u.1, discCoreMap4D_eq_core C.disc u]
    rw [hpt]
    by_cases hCu : C.disc.core u ∈ Ω_slide
    · right; by_contra hnot
      exact hnot ((Φ_sl.injective (hΦsl_out _ hnot)).symm ▸ hCu)
    · left; rw [hΦsl_out _ hCu]; exact mem_range_self u
  have hCsl_disj_Kboth : Disjoint (range C_sl.disc.core) (K_keep ∪ K_extra) := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ (hyK | hyEx)
    · exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ_sl.injective (hΦsl_Z _ (Or.inl (hKkeep_Z hyK))).symm) ▸ hyK)
    · exact disjoint_left.mp hC_disj_Kex hyC ((Φ_sl.injective (hΦsl_Z _ (Or.inr (Or.inr hyEx))).symm) ▸ hyEx)
  have hCsl_disj_Kdual : Disjoint (range C_sl.disc.core) K_dual := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyD
    exact disjoint_left.mp hC_disj_Kdual hyC ((Φ_sl.injective (hΦsl_Z _ (Or.inr hyD)).symm) ▸ hyD)
  have hCsl_hit_S : ∀ i : Fin n, C_sl.disc.core (y_hit i) ∈ Φ_emb '' S.image := fun i => by
    change y_hit i ∈ {u : ClosedD2 | C_sl.disc.core u ∈ Φ_emb '' S.image}; rw [hSetsl]; exact hyhit_mem i
  have hCsl_transv_F : ∀ i : Fin n,
      manifoldTransverseSign4D orient (discCoreMap4D C_sl.disc) (discCoreMap4D DS.F_patch)
        (y_hit i).1 (x_t i).1 ≠ 0 := fun i => by
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodsl.2 (y_hit i) (hCsl_hit_S i)
    have hz := (DS.z_props (x_t i)).1
    have hz_src := ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2)
    have hz_s : S.sites.planeInclusion (DS.z_patch (x_t i)) ∈ S.sites.surface :=
      (S.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hxi_eq_z : xi = S.sites.planeInclusion (DS.z_patch (x_t i)) :=
      S.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (hΦ_inj (hImg_sub (mem_image_of_mem _ hxi_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).trans (DS.z_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ _ hz_src] at hxi_sign
    have hEq_pt : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D DS.F_patch (x_t i).1 := by
      rw [discCoreMap4D_eq_core C_sl.disc, discCoreMap4D_eq_core DS.F_patch]; exact hDonesl i i.2
    exact DS.F_transv_of_plane (discCoreMap4D C_sl.disc) (y_hit i).1 (x_t i).1 (hxt_open i) hEq_pt hxi_sign
  obtain ⟨D_fin, hDf_U, hDf_sub, hDf_gen, hDf_si, hDf_germ, hDf_S, hDf_Kboth⟩ :=
    ft02c2_elim_slid_hits_on_patch orient C_sl S hUroom_open hCsl_open_U hUdual_U
      (hKkeep_cpt.union hKex_cpt) hCsl_disj_Kboth hKkeep_dual hGensl hn_le DS K_V hKV_cpt hKV_sub hBm_intKV
      M1 hM1_sub hM1_open hM1_core hM1_cm hM1_inj hM1_col
      (fun q => hCsl_disj_Kdual.mono_right (subset_union_left.trans' (subset_iUnion_of_subset q (union_subset
        (union_subset (by rintro _ ⟨u, rfl⟩; exact Or.inl (Or.inl (mem_range_self _)))
          (by rintro _ ⟨u, rfl⟩; exact Or.inl (Or.inr (mem_range_self _))))
        subset_union_right))))
      y_hit x_t hyhit_inj hxt_inj (fun i => (hGoodsl.2 (y_hit i) (hCsl_hit_S i)).1) hxt_open
      (fun i q hEq => hxt_nB i q.castSucc (by
        have h1 : x_t i = ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩ := Subtype.ext hEq
        simp [z_g, z_end, h1, hrz_pos.le]))
      (fun i => hDonesl i i.2)
      (fun i => (hGoodsl.2 (y_hit i) (hCsl_hit_S i)).2.1)
      (fun u huS => by
        have hu_mem : u ∈ hGood.1.toFinset := by
          rw [hGood.1.mem_toFinset]
          change u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_emb '' S.image}; rw [← hSetsl]; exact huS
        exact ⟨eHits.symm ⟨u, hu_mem⟩, (congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)).symm⟩)
      hCsl_transv_F
  exact ⟨D_fin, hDf_U, hDf_sub.trans (union_subset (hCsl_core_sub.trans subset_union_left) subset_union_right),
    hDf_gen, hDf_si.trans hsisl, hDf_germ.trans hgsl, hDf_S, hDf_Kboth⟩

/-! ## Section 2 — Two-Call Push-Off + Push-Down to Stage 3 Protecting `D_pos3` & Live Slot -/

/-- Active push-down locus of `dec.h₂ i₁ i₂` lies inside `(⋃ i₃, (dec.h₃ i₁ i₂ i₃).support) ∪ r₃.axisCircles`! -/
lemma s1_02A1_activeAboveRoot_h2_subset
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    p1bStep2_towerActiveAboveRoot (dec.h₂ i₁ i₂) ⊆
      (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support) ∪
        ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  rw [dec.eq₃ i₁ i₂, p1bStep2_towerActiveAboveRoot]
  refine union_subset (iUnion_subset fun i₃ => union_subset ?_ ?_) (by simp)
  · cases h4 : dec.h₃ i₁ i₂ i₃ with
    | terminal _ => exact empty_subset _
    | attach r₄ h₄ =>
      refine union_subset ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact Or.inl (mem_iUnion.mpr ⟨i₃, h4 ▸ Tower.stage h₄ (r₄.body (mem_image_of_mem _ hx.1.1))⟩)
      · rw [singleton_subset_iff]
        exact Or.inr ⟨_, (dec.r₃ i₁ i₂).surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 p1bStep2_unitI, rfl⟩
  · exact ((s2p2_activeAboveRoot_sub_interior (ha₃.sub i₃)).trans (Tower.nostrict _)).trans
      ((subset_iUnion (fun i₃ => (dec.h₃ i₁ i₂ i₃).support) i₃).trans subset_union_left)

set_option maxHeartbeats 2400000 in
/-- Two-call push-off + tower push-down (`p1bStep3_clear_outletDisk_crossings_to_stage6` +
`p1bStep2_pushDown_tower_to_root`) clearing one `cap7_pos` disk `G` onto `r₃ = dec.r₃ i₁ i₂` while
fixing ANY closed `K_prot` disjoint from `T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₂ i₁ i₂)` and
`T6.Φ '' (T6.tower.terminalBoundary s).support` (natively protecting `D_pos3` and `slot_r3`!). -/
theorem s1_02A1_push_one_cap7_to_r3_rich
    {ε : ControlRadius} {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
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
    (hΩs_open : IsOpen Ω_sub1E) (hG_Ωs : range G.disc.disc.core ⊆ Ω_sub1E)
    (hΩW_open : IsOpen Ω_W) (hΩW_h2 : T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ Ω_W)
    (hObdy_open : IsOpen O_bdy) (hObdy_bdy : range b.map ⊆ O_bdy)
    (hObdy_disj : Disjoint (closure O_bdy) (T6.baseCarrier ∪ range G.disc.disc.core))
    (hKprot_cl : IsClosed K_prot)
    (hKprot_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (hCG_disj_Kprot : Disjoint (range C.disc.core ∩ range G.disc.disc.core) K_prot)
    (hKprot_disj_sBdy : Disjoint K_prot (T6.Φ '' (T6.tower.terminalBoundary s).support))
    (hKprot_disj_act : Disjoint K_prot (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₂ i₁ i₂)))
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
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  rcases hσ : dec.terminalToSigma s with ⟨⟨j₁, j₂, i₃, i₄, i₅⟩, o_s⟩
  rw [hσ] at hs_handle; dsimp only at hs_handle
  have hj₁ : j₁ = i₁ := (Sigma.mk.inj hs_handle).1
  subst j₁
  have hj₂ : j₂ = i₂ := eq_of_heq (Sigma.mk.inj hs_handle).2
  subst j₂
  let r₃ := dec.r₃ i₁ i₂
  let r₄ := dec.r₄ i₁ i₂ i₃
  let r₅ := dec.r₅ i₁ i₂ i₃ i₄
  let r₆ := dec.r₆ i₁ i₂ i₃ i₄ i₅
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach r₄ (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach r₅ (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hT_sub_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
  have hh2_sub_T : (dec.h₂ i₁ i₂).support ⊆ T6.tower.support := (s2p2_h2_sub_h1 dec i₁ i₂).trans (s2p2_h1_sub dec i₁)
  have hh3_sub_T : (dec.h₃ i₁ i₂ i₃).support ⊆ T6.tower.support := (s2p2_h3_sub_h2 dec i₁ i₂ i₃).trans hh2_sub_T
  have hh4_sub_T : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T6.tower.support := (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄).trans hh3_sub_T
  have hh5_sub_T : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.tower.support := (s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅).trans hh4_sub_T
  have hR6_sub_h5 : r₆.surface.image ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := r₆.body.trans (s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅)
  have hR6_T : r₆.surface.image ⊆ T6.tower.support := hR6_sub_h5.trans hh5_sub_T
  have hR6_W : r₆.surface.image ⊆ T6.W := hR6_T.trans hT_sub_W
  have hR3_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support := r₃.body.trans (s2p2_r3_sub_h2 dec i₁ i₂)
  have hR3_W : r₃.surface.image ⊆ T6.W := (hR3_sub_h2.trans hh2_sub_T).trans hT_sub_W
  have hst_int : r₆.interiorSupport = (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    s2p2_stage6_int_eq_h5_int dec T6.admissible i₁ i₂ i₃ i₄ i₅
  obtain ⟨hst_i4, hst_i3, hst_i2, hst_i1⟩ := s2p2_stage6_int_chain dec T6.admissible i₁ i₂ i₃ i₄ i₅
  have hG_bdy_eq : G.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} =
      T6.Φ '' (T6.tower.terminalBoundary s).support := p1bStep3_outletDisk_core_bdy_eq G
  have htb_germ : SameBoundaryGerm (T6.tower.terminalBoundary s).chart (r₆.surface.outgoingBoundary o_s.1).chart := by
    have hs_eq : s = dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o_s⟩ := by
      rw [← hσ]; exact (dec.terminalToSigma.symm_apply_apply s).symm
    rw [hs_eq, dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s]
    exact ha₆.entry o_s
  have htb_supp : (T6.tower.terminalBoundary s).support = (r₆.surface.outgoingBoundary o_s.1).support :=
    htb_germ.framedCircle_image_eq
  have hFree_second : ∀ {f : TorusFactor}, IsFreeFactor .partiallyCapped f → f = .second := by
    rintro (_ | _) h
    · cases h with | inl h1 => cases h1 | inr h2 => exact h2
    · rfl
  have hrot_s : r₆.surface.outletRotation o_s.1 = 1 := r₆.freeFactorUntwisted o_s.1 o_s.2
  let G_r6 := p1bStep3_outletDisk_retag_germ htb_germ G
  -- Step 1: Compact `K_rest1 := T6.Φ '' (T6.tower.support \ r₆.interiorSupport ∪ T6.L) ∪ collar`!
  let K_restT : Set complexTwoSpace := T6.tower.support \ r₆.interiorSupport
  have hKrestT_cpt : IsCompact K_restT := s2p2_K_rest_T_isCompact dec T6.admissible ⟨i₁, i₂, i₃, i₄, i₅⟩
  let K_rest1 : Set M := T6.Φ '' (K_restT ∪ T6.L) ∪ range T6.collar.collarMap
  have hKrest1_cpt : IsCompact K_rest1 :=
    ((hKrestT_cpt.union T6.compactL).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset_union_left _ sdiff_subset).trans T6.base_sub))).union
      (isCompact_range T6.collar.isEmbedding.continuous)
  have hKrest1_sub_base : K_rest1 ⊆ T6.baseCarrier :=
    union_subset_union_left _ (image_mono (union_subset_union_left _ sdiff_subset))
  -- Also include `r₆.cap p` images in `K_rest1` (actually `r₆.cap p` interior is in `r₆.interiorSupport`, so add caps separately):
  let K_caps6 : Set M := T6.Φ '' (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image)
  have hKcaps6_sub_T : (⋃ p ∈ r₆.surface.sites.sites, (r₆.cap p).image) ⊆ T6.tower.support :=
    iUnion₂_subset fun p hp => (r₆.caps rfl hp).trans (r₆.nostrict.trans ((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅).trans hh5_sub_T))
  have hKcaps6_cpt : IsCompact K_caps6 :=
    (r₆.surface.sites.finite.isCompact_biUnion fun p _ => (r₆.cap p).isCompact_image).image_of_continuousOn
      (T6.smooth.continuousOn.mono (hKcaps6_sub_T.trans hT_sub_W))
  let Z_1 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ K_rest1 ∪ K_caps6
  have hclZ1_eq : closure Z_1 = OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ K_rest1 ∪ K_caps6 := by
    simp only [Z_1, closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      hKrest1_cpt.isClosed.closure_eq, hKcaps6_cpt.isClosed.closure_eq]
  have hG_Krest1_disj : Disjoint (range G.disc.disc.core) K_rest1 := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hR
    by_cases hu : ‖u.1‖ < 1
    · exact hG_open_own u.1 hu (by change discCoreMap4D G.disc.disc u.1 ∈ _; rw [discCoreMap4D_eq_core G.disc.disc u]; exact hKrest1_sub_base hR)
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hmem : G.disc.disc.core u ∈ T6.Φ '' (r₆.surface.outgoingBoundary o_s.1).support := by
        rw [← htb_supp, ← hG_bdy_eq]; exact ⟨u, hu1, rfl⟩
      rcases hmem with ⟨z, hz, hzEq⟩
      have hz_int : z ∈ r₆.interiorSupport := Or.inl (r₆.surface.outgoingBoundary_subset_interior o_s.1 hz)
      have hz_h1 : z ∈ (dec.h₁ i₁).support :=
        (s2p2_h2_sub_h1 dec i₁ i₂) ((s2p2_h3_sub_h2 dec i₁ i₂ i₃) ((s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄)
          ((s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅) ((s2p2_r6_sub_h5 dec i₁ i₂ i₃ i₄ i₅) (r₆.nostrict hz_int)))))
      rcases hR with ⟨w, hwT | hwL, hwEq⟩ | hCol'
      · exact hwT.2 (T6.injective (T6.base_sub (Or.inl hwT.1)) (hT_sub_W (s2p2_h1_sub dec i₁ hz_h1))
          (hwEq.trans hzEq.symm) ▸ hz_int)
      · exact disjoint_left.mp (hCol_l i₁) (Or.inr ⟨w, hwL, hwEq⟩) ⟨z, hz_h1, hzEq⟩
      · exact disjoint_left.mp (hCol_l i₁) (Or.inl hCol') ⟨z, hz_h1, hzEq⟩
  have hG_Kcaps6_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_caps6}.Finite := by
    let u1 : ClosedD2 := ⟨complexToEuc2CLE_A8 (1 : ℂ),
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm, norm_one])⟩
    refine (finite_singleton u1).subset fun u hu => ?_
    rcases hu with ⟨z, hzCap, hEq⟩
    have hu1 : ‖u.1‖ = 1 := by
      by_contra hne1
      have hlt : ‖u.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hne1
      exact hG_open_own u.1 hlt (by change discCoreMap4D G.disc.disc u.1 ∈ _; rw [discCoreMap4D_eq_core G.disc.disc u, ← hEq]; exact Or.inl ⟨z, Or.inl (hKcaps6_sub_T hzCap), rfl⟩)
    let w : ℂ := complexToEuc2CLE_A8.symm u.1
    have hw1 : ‖w‖ = 1 := (complexToEuc2CLE_A8_symm_norm u.1).trans hu1
    have hcol := G_r6.collar.self_of_nhdsSet (show ((w, (0 : ℂ)) : complexTwoSpace) ∈ attachingCircle from attachingCircle_iff.mpr ⟨hw1, rfl⟩)
    have h2 : complexTwoToEuc4CLE_A8 (w, 0) = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [w, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change T6.Φ ((r₆.surface.outgoingBoundary o_s.1).chart (w, 0)) =
      G.disc.disc.extMap (complexTwoToEuc4CLE_A8 (w, 0)) at hcol
    rw [h2, G.disc.disc.extMap_eq] at hcol
    let wu : unitCircle := ⟨w, mem_unitCircleSet.mpr hw1⟩
    have hz_eq : z = r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 wu) :=
      T6.injective (hT_sub_W (hKcaps6_sub_T hzCap))
        (hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1))
        (hEq.trans (hcol.symm.trans (congrArg T6.Φ (congrFun (r₆.surface.circle_outgoingBoundary o_s.1) wu))))
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hzCap
    have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
      r₆.contact rfl hp ▸ ⟨hz_eq ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 wu)).1, hzp⟩
    rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
      (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
    obtain ⟨v, hv⟩ := hct
    obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap (show (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
        (r₆.surface.outgoingBoundary o_s.1).circle wu by rw [hv, hz_eq, r₆.surface.circle_outgoingBoundary o_s.1]; rfl)
    rw [hFree_second o_s.2] at h2ov
    have hw_eq1 : w = 1 := congrArg Subtype.val (congrArg Prod.snd h2ov).symm
    rw [mem_singleton_iff]; apply Subtype.ext; change u.1 = complexToEuc2CLE_A8 (1 : ℂ)
    rw [← hw_eq1]; exact (complexToEuc2CLE_A8.apply_symm_apply u.1).symm
  have hGZ1_fin : {u : ClosedD2 | G_r6.disc.disc.core u ∈ closure Z_1}.Finite := by
    rw [hclZ1_eq]
    refine (hKprot_G_fin.union hG_Kcaps6_fin).subset fun u hu => ?_
    rcases hu with (((hO | hK) | hOb) | hR) | hCap
    · exact (disjoint_left.mp G.disc.disc.disjoint_K (G.disc.disc.range_core_subset (mem_range_self u)) hO).elim
    · exact Or.inl hK
    · exact (disjoint_left.mp hObdy_disj hOb (Or.inr (mem_range_self u))).elim
    · exact (disjoint_left.mp hG_Krest1_disj (mem_range_self u) hR).elim
    · exact Or.inr hCap
  let q_seam : M := T6.Φ (r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI))
  have hqSeam_sBdy : q_seam ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
    rw [htb_supp, (r₆.surface.outgoingBoundary o_s.1).image_eq_range_circle]
    exact ⟨_, ⟨p1bStep2_unitI, (r₆.surface.circle_outgoingBoundary o_s.1).symm ▸ rfl⟩, rfl⟩
  have hqSeam_G : q_seam ∈ range G.disc.disc.core := by
    obtain ⟨u, _, hEq⟩ := hG_bdy_eq.symm ▸ hqSeam_sBdy; exact ⟨u, hEq⟩
  have hqSeam_nclZ1 : q_seam ∉ closure Z_1 := by
    rw [hclZ1_eq]
    have hq_W : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o_s.1.1.1 o_s.1.2 p1bStep2_unitI) ∈ T6.W :=
      hR6_W (mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1)
    rintro ((((hO | hK) | hOb) | hR) | hCap)
    · exact H5.U_sub_ext l (T6.image_sub ⟨_, hq_W, rfl⟩) hO
    · exact disjoint_left.mp hKprot_disj_sBdy hK hqSeam_sBdy
    · exact disjoint_left.mp hObdy_disj hOb (Or.inr hqSeam_G)
    · exact disjoint_left.mp hG_Krest1_disj hqSeam_G hR
    · obtain ⟨z, hzCap, hEq⟩ := hCap
      have hzz := T6.injective (hT_sub_W (hKcaps6_sub_T hzCap)) hq_W hEq
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hzCap
      have hct : z ∈ (r₆.cap p).attachingBoundary.support :=
        r₆.contact rfl hp ▸ ⟨hzz ▸ mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
          (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, hzp⟩
      rw [(r₆.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq,
        (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      obtain ⟨_, h2ov⟩ := FramedSurface.outlet_overlap (show (r₆.surface.outgoingBoundary (⟨p, hp⟩, .first)).circle v =
          (r₆.surface.outgoingBoundary o_s.1).circle p1bStep2_unitI by rw [hv, hzz, r₆.surface.circle_outgoingBoundary o_s.1]; rfl)
      rw [hFree_second o_s.2] at h2ov
      have him := congrArg Complex.im (congrArg Subtype.val (congrArg Prod.snd h2ov).symm)
      norm_num [p1bStep2_unitI] at him
  have hC_disj_r6 : Disjoint (range C.disc.core) (T6.Φ '' r₆.surface.image) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
    by_cases hr3 : T6.Φ z ∈ T6.Φ '' r₃.surface.image
    · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hGood_r3.2 u (hEq ▸ hr3)
      have hzx := T6.injective (hR6_W hz) (hR3_W (mem_image_of_mem _ hx_reg.1.1)) (hEq.trans hxEq.symm)
      have hct : r₃.surface.parametrization x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
        ha₃.contact i₃ ▸ ⟨r₃.body (mem_image_of_mem _ hx_reg.1.1),
          hzx ▸ (s2p2_h4_sub_h3 dec i₁ i₂ i₃ i₄) ((s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ i₅) (hR6_sub_h5 hz))⟩
      rw [(ha₃.entry i₃).framedCircle_image_eq, (r₃.outletCircle i₃).image_eq_range_circle] at hct
      obtain ⟨v, hv⟩ := hct
      have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
        (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)).1
        (by rw [← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary i₃.1]; rfl)
      exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)
    · exact disjoint_left.mp hC_disj_base_sdiff (mem_range_self u) ⟨hEq ▸ Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩, hEq ▸ hr3⟩
  let X_keep1 : Set M := X_keep ∪ (range C.disc.core ∩ T6.Φ '' r₃.surface.image)
  have hXk1_fin : X_keep1.Finite := hX_fin.union ((hGood_r3.1.image C.disc.core).subset (by
    rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩))
  have hXk1_disj_G : Disjoint X_keep1 (range G.disc.disc.core) :=
    hX_disj_G.union_left (disjoint_left.mpr (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩⟩ ⟨u, huEq⟩
      have hzK : z ∈ K_restT := ⟨(hR3_sub_h2 hz |> hh2_sub_T), fun hInt =>
        disjoint_left.mp (ha₃.interior_disjoint i₃) (hst_i3 hInt) (r₃.body hz)⟩
      exact disjoint_left.mp hG_Krest1_disj ⟨u, huEq⟩ (Or.inl ⟨z, Or.inl hzK, rfl⟩)))
  have hqSeam_nC : q_seam ∉ range C.disc.core := fun hC =>
    disjoint_left.mp hC_disj_r6 hC ⟨_, mem_image_of_mem _ (r₆.surface.sites.axisCircles_subset_interior
      (r₆.surface.sites.generatingCircle_axisCircles o_s.1.1.2 o_s.1.2 p1bStep2_unitI)).1, rfl⟩
  have hCG_nclZ1 : Disjoint (range C.disc.core ∩ range G_r6.disc.disc.core) (closure Z_1) := by
    rw [hclZ1_eq, disjoint_left]; rintro _ ⟨⟨u, rfl⟩, ⟨y, hyEq⟩⟩ ((((hO | hK) | hOb) | hR) | hCap)
    · exact disjoint_left.mp G.disc.disc.disjoint_K (G.disc.disc.range_core_subset ⟨y, hyEq⟩) hO
    · exact disjoint_left.mp hCG_disj_Kprot ⟨⟨u, rfl⟩, ⟨y, hyEq⟩⟩ hK
    · exact disjoint_left.mp hObdy_disj hOb (Or.inr ⟨y, hyEq⟩)
    · exact disjoint_left.mp hG_Krest1_disj ⟨y, hyEq⟩ hR
    · have hy_lt : ‖y.1‖ < 1 := (hCG_transv u y hyEq.symm).2.1
      rcases hCap with ⟨z, hzCap, hzEq⟩
      have hyEq' : G.disc.disc.core y = C.disc.core u := hyEq
      exact hG_open_own y.1 hy_lt (by change discCoreMap4D G.disc.disc y.1 ∈ _; rw [discCoreMap4D_eq_core G.disc.disc y, hyEq', ← hzEq]; exact Or.inl ⟨z, Or.inl (hKcaps6_sub_T hzCap), rfl⟩)
  obtain ⟨Φ₁, C₁, O_X1, hOX1_o, hXk1_OX1, hΦ₁_out, hΦ₁_Z1, hΦ₁_OX1,
      hFr₁, hFr₁_s, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgerm₁, hC1_disj_G, hGood_r6_sdiff⟩ :=
    p1bStep3_clear_outletDisk_crossings_to_stage6 P.orient C r₆.surface
      T6.openW T6.smooth T6.injective T6.regular hR6_W o_s.1 hrot_s G_r6 hG_fin
      (fun u hu hR6 => hG_open_own u hu (by rcases hR6 with ⟨z, hz, hEq⟩; exact hEq ▸ Or.inl ⟨z, Or.inl (hR6_T hz), rfl⟩))
      (empty_subset _) (disjoint_empty _) hΩs_open hG_Ωs hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      hGZ1_fin hqSeam_nclZ1 hqSeam_nC (fun h => disjoint_left.mp hXk1_disj_G h hqSeam_G)
      hXk1_fin hXk1_disj_G hCG_fin hCG_transv hCG_simple_C hCG_simple_G hCG_nclZ1
      (by simpa [sdiff_empty] using hC_disj_r6) hGen
  have hGood_r6 : P1BStep2GoodSurfaceHits P.orient C₁ r₆.surface T6.Φ :=
    ⟨by simpa [sdiff_empty] using hGood_r6_sdiff.1, fun u hu => by
      obtain ⟨h1, h2, _, x, hx, hEq, hs⟩ := hGood_r6_sdiff.2 u ⟨hu, notMem_empty _⟩
      exact ⟨h1, h2, x, hx, hEq, hs⟩⟩
  have hC1_disj_Krest1_nonR3 : Disjoint (range C₁.disc.core) (K_rest1 \ T6.Φ '' r₃.surface.image) := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ ⟨hyR, hyNR⟩
    exact disjoint_left.mp hC_disj_base_sdiff hyC
      ⟨hKrest1_sub_base ((Φ₁.injective (hΦ₁_Z1 _ (Or.inl (Or.inr hyR))).symm) ▸ hyR),
       (Φ₁.injective (hΦ₁_Z1 _ (Or.inl (Or.inr hyR))).symm) ▸ hyNR⟩
  have hC1_disj_Kcaps6 : Disjoint (range C₁.disc.core) K_caps6 := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyCap
    have hyC_in : y ∈ K_caps6 := (Φ₁.injective (hΦ₁_Z1 _ (Or.inr hyCap)).symm) ▸ hyCap
    rcases hyC_in with ⟨z, hzCap, rfl⟩
    refine disjoint_left.mp hC_disj_base_sdiff hyC ⟨Or.inl ⟨z, Or.inl (hKcaps6_sub_T hzCap), rfl⟩, ?_⟩
    rintro ⟨w, hwR3, hwEq⟩
    have hzw := T6.injective (hT_sub_W (hKcaps6_sub_T hzCap)) (hR3_W hwR3) hwEq.symm
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hzCap
    have hz_h5 : z ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _ (r₆.caps rfl hp hzp)
    exact disjoint_left.mp (ha₃.interior_disjoint i₃) (hst_i3 (hst_int.symm ▸ hz_h5)) (hzw ▸ r₃.body hwR3)
  have hGood_r3_1 : P1BStep2GoodSurfaceHits P.orient C₁ r₃.surface T6.Φ := by
    have hR3_sub_Krest1 : T6.Φ '' r₃.surface.image ⊆ K_rest1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inl ⟨z, Or.inl ⟨hR3_sub_h2 hz |> hh2_sub_T, fun hInt =>
        disjoint_left.mp (ha₃.interior_disjoint i₃) (hst_i3 hInt) (r₃.body hz)⟩, rfl⟩
    have hCore1 (u : ClosedD2) : C₁.disc.core u = Φ₁ (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C.disc u]
    have hSet : {u : ClosedD2 | C₁.disc.core u ∈ T6.Φ '' r₃.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' r₃.surface.image} := by
      ext u; simp only [Set.mem_ofPred_eq]; constructor
      · intro hu
        have hfix := hΦ₁_Z1 _ (Or.inl (Or.inr (hR3_sub_Krest1 hu)))
        exact (Φ₁.injective ((hCore1 u).symm.trans hfix.symm)).symm ▸ hu
      · intro hu
        rw [hCore1 u, hΦ₁_Z1 _ (Or.inl (Or.inr (hR3_sub_Krest1 hu)))]; exact hu
    refine ⟨hSet.symm ▸ hGood_r3.1, fun u hu => ?_⟩
    have hu0 : C.disc.core u ∈ T6.Φ '' r₃.surface.image := by
      change u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' r₃.surface.image}; rw [← hSet]; exact hu
    obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sign⟩ := hGood_r3.2 u hu0
    have hmemO : C.disc.core u ∈ O_X1 := hXk1_OX1 (Or.inr ⟨mem_range_self u, hu0⟩)
    have hfix : C₁.disc.core u = C.disc.core u := (hCore1 u).trans (hΦ₁_OX1 _ hmemO)
    have hev : discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
      have hcont : ContinuousAt (discCoreMap4D C.disc) u.1 :=
        (C.disc.contMDiff_extMap.continuous.comp
          (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt
      filter_upwards [hcont.eventually (hOX1_o.mem_nhds (discCoreMap4D_eq_core C.disc u ▸ hmemO))] with v hv
      rw [hCo₁_pt v, hΦ₁_OX1 _ hv]
    refine ⟨huO, fun v hv => huniq v (Φ₁.injective ((hCore1 v).symm.trans (hv.trans (hCore1 u)))),
      x, hx_reg, hx_eq.trans hfix.symm, ?_⟩
    rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient r₃.surface T6.Φ _ hev]; exact hx_sign
  -- Step 2: `P1BStep2GoodTowerHits P.orient C₁ (dec.h₂ i₁ i₂) T6.Φ` + ONE call to `p1bStep2_pushDown_tower_to_root`!
  have hdisj_of_Krest {A : Set complexTwoSpace} (hA : A ⊆ K_restT) (hA_r3 : Disjoint A r₃.surface.image) :
      Disjoint (range C₁.disc.core) (T6.Φ '' A) :=
    hC1_disj_Krest1_nonR3.mono_right (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨Or.inl ⟨z, Or.inl (hA hz), rfl⟩, fun ⟨w, hw, hwEq⟩ =>
        disjoint_left.mp hA_r3 hz (T6.injective (hT_sub_W (hA hz).1) (hR3_W hw) hwEq.symm ▸ hw)⟩)
  have hKrest_all {A : Set complexTwoSpace} (hsub : A ⊆ T6.tower.support) (hd : Disjoint r₆.interiorSupport A) :
      A ⊆ K_restT := fun _ hx => ⟨hsub hx, fun hs => disjoint_left.mp hd hs hx⟩
  have hGood_h2 : P1BStep2GoodTowerHits P.orient C₁ (dec.h₂ i₁ i₂) T6.Φ := by
    have hGood_h5 : P1BStep2GoodTowerHits P.orient C₁ (dec.h₅ i₁ i₂ i₃ i₄ i₅) T6.Φ := by
      rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]
      refine ⟨hGood_r6, fun _ q hq => s2p2_goodSurfaceHits_of_disjoint P.orient C₁ _ T6.Φ
          (hC1_disj_Kcaps6.mono_right (image_mono (subset_biUnion_of_mem (u := fun p => (r₆.cap p).image) hq))), fun o' => ?_⟩
      rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o']
      change Disjoint (range C₁.disc.core) (T6.Φ '' (dec.h₆ i₁ i₂ i₃ i₄ i₅ o').attachingBoundary.support)
      rw [(ha₆.entry o').framedCircle_image_eq, disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨y, hyO, hyEq⟩
      have hyS : y ∈ r₆.surface.image := s2p2_surf_int_sub_image r₆.surface (r₆.surface.outgoingBoundary_subset_interior o'.1 hyO)
      obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := hGood_r6.2 u ⟨y, hyS, hyEq⟩
      rw [(r₆.outletCircle o').image_eq_range_circle] at hyO
      obtain ⟨v, hv⟩ := hyO
      have hxy := T6.injective (hR6_W (mem_image_of_mem _ hx_reg.1.1)) (hR6_W hyS) (hx_eq.trans hyEq.symm)
      have hv_eq : r₆.surface.parametrization (r₆.surface.sites.generatingCircle o'.1.1.1 o'.1.2 v) = y := by
        rw [← hv, TowerStage.outletCircle, r₆.surface.circle_outgoingBoundary o'.1]; rfl
      have hux := r₆.surface.embeddingOn_parametrization.injOn hx_reg.1.1
        (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles o'.1.1.2 o'.1.2 v)).1
        (hxy.trans hv_eq.symm)
      exact hx_reg.2 (hux ▸ r₆.surface.sites.generatingCircle_axisCircles o'.1.1.2 o'.1.2 v)
    have hGood_h4 : P1BStep2GoodTowerHits P.orient C₁ (dec.h₄ i₁ i₂ i₃ i₄) T6.Φ := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]
      refine ⟨s2p2_goodSurfaceHits_of_disjoint P.orient C₁ _ T6.Φ
          (hdisj_of_Krest (hKrest_all ((r₅.body.trans (s2p2_r5_sub_h4 dec i₁ i₂ i₃ i₄)).trans hh4_sub_T)
            ((ha₅.interior_disjoint i₅).mono hst_int.subset r₅.body))
            ((ha₃.interior_disjoint i₃).mono (fun z hz =>
              (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄)
                ((s2p2_r5_sub_h4 dec i₁ i₂ i₃ i₄) (r₅.body hz))) r₃.body)),
        (fun h => by cases h), fun b₅ => ?_⟩
      by_cases h5 : b₅ = i₅
      · subst b₅; exact hGood_h5
      · exact s2p2_goodTowerHits_of_disjoint P.orient C₁ _ T6.Φ
          (hdisj_of_Krest (hKrest_all ((s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ b₅).trans hh4_sub_T)
            ((ha₅.sibling_interior_disjoint (Ne.symm h5)).mono_left hst_int.subset))
            ((ha₃.interior_disjoint i₃).mono (fun z hz =>
              (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ ha₄.inside i₄)
                ((s2p2_h5_sub_h4 dec i₁ i₂ i₃ i₄ b₅) hz)) r₃.body))
    have hGood_h3 : P1BStep2GoodTowerHits P.orient C₁ (dec.h₃ i₁ i₂ i₃) T6.Φ := by
      rw [dec.eq₄ i₁ i₂ i₃]
      refine ⟨s2p2_goodSurfaceHits_of_disjoint P.orient C₁ _ T6.Φ ?_,
        (fun h => by cases h), fun b₄ => ?_⟩
      · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
        by_cases hzr3 : T6.Φ z ∈ T6.Φ '' r₃.surface.image
        · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hGood_r3_1.2 u (hEq ▸ hzr3)
          have hzx := T6.injective (hT_sub_W (hh3_sub_T (s2p2_r4_sub_h3 dec i₁ i₂ i₃ (r₄.body hz))))
            (hR3_W (mem_image_of_mem _ hx_reg.1.1)) (hEq.trans hxEq.symm)
          have hct : r₃.surface.parametrization x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
            ha₃.contact i₃ ▸ ⟨r₃.body (mem_image_of_mem _ hx_reg.1.1), hzx ▸ s2p2_r4_sub_h3 dec i₁ i₂ i₃ (r₄.body hz)⟩
          rw [(ha₃.entry i₃).framedCircle_image_eq, (r₃.outletCircle i₃).image_eq_range_circle] at hct
          obtain ⟨v, hv⟩ := hct
          have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
            (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)).1
            (by rw [← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary i₃.1]; rfl)
          exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)
        · exact disjoint_left.mp hC1_disj_Krest1_nonR3 (mem_range_self u)
            ⟨Or.inl ⟨z, Or.inl ⟨hh3_sub_T (s2p2_r4_sub_h3 dec i₁ i₂ i₃ (r₄.body hz)),
              fun hInt => disjoint_left.mp (ha₄.interior_disjoint i₄) (hst_i4 hInt) (r₄.body hz)⟩, hEq⟩, hEq ▸ hzr3⟩
      · by_cases h4 : b₄ = i₄
        · subst b₄; exact hGood_h4
        · exact s2p2_goodTowerHits_of_disjoint P.orient C₁ _ T6.Φ
            (hdisj_of_Krest (hKrest_all ((s2p2_h4_sub_h3 dec i₁ i₂ i₃ b₄).trans hh3_sub_T)
              ((ha₄.sibling_interior_disjoint (Ne.symm h4)).mono_left hst_i4))
              ((ha₃.interior_disjoint i₃).mono (fun z hz =>
                (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ ha₄.inside b₄) hz) r₃.body))
    rw [dec.eq₃ i₁ i₂]
    refine ⟨hGood_r3_1, (fun h => by cases h), fun b₃ => ?_⟩
    by_cases h3 : b₃ = i₃
    · subst b₃; exact hGood_h3
    · exact s2p2_goodTowerHits_of_disjoint P.orient C₁ _ T6.Φ (by
        rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨z, hz, hEq⟩
        by_cases hzr3 : T6.Φ z ∈ T6.Φ '' r₃.surface.image
        · obtain ⟨_, _, x, hx_reg, hxEq, _⟩ := hGood_r3_1.2 u (hEq ▸ hzr3)
          have hzx := T6.injective (hT_sub_W (hh2_sub_T (s2p2_h3_sub_h2 dec i₁ i₂ b₃ hz)))
            (hR3_W (mem_image_of_mem _ hx_reg.1.1)) (hEq.trans hxEq.symm)
          have hct : r₃.surface.parametrization x ∈ (dec.h₃ i₁ i₂ b₃).attachingBoundary.support :=
            ha₃.contact b₃ ▸ ⟨r₃.body (mem_image_of_mem _ hx_reg.1.1), hzx ▸ hz⟩
          rw [(ha₃.entry b₃).framedCircle_image_eq, (r₃.outletCircle b₃).image_eq_range_circle] at hct
          obtain ⟨v, hv⟩ := hct
          have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
            (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles b₃.1.1.2 b₃.1.2 v)).1
            (by rw [← hv, TowerStage.outletCircle, r₃.surface.circle_outgoingBoundary b₃.1]; rfl)
          exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles b₃.1.1.2 b₃.1.2 v)
        · exact disjoint_left.mp hC1_disj_Krest1_nonR3 (mem_range_self u)
            ⟨Or.inl ⟨z, Or.inl ⟨hh2_sub_T (s2p2_h3_sub_h2 dec i₁ i₂ b₃ hz),
              fun hInt => disjoint_left.mp (ha₃.sibling_interior_disjoint (Ne.symm h3)) (hst_i3 hInt) hz⟩, hEq⟩, hEq ▸ hzr3⟩)
  -- `K_out_h2` = all of `T6.baseCarrier` outside `(dec.h₂ i₁ i₂).interiorSupport`:
  let S_out_h2 : Set complexTwoSpace :=
    dec.r₁.support ∪ (⋃ b₁ : dec.r₁.Outlet, if b₁ = i₁ then ∅ else (dec.h₁ b₁).support) ∪
      (dec.r₂ i₁).support ∪ (⋃ b₂ : (dec.r₂ i₁).Outlet, if b₂ = i₂ then ∅ else (dec.h₂ i₁ b₂).support)
  have hSout_cpt : IsCompact S_out_h2 :=
    ((dec.r₁.compact_support.union (isCompact_iUnion fun b₁ => by split_ifs; exact isCompact_empty; exact (dec.h₁ b₁).compact_support)).union
      (dec.r₂ i₁).compact_support).union
      (isCompact_iUnion fun b₂ => by split_ifs; exact isCompact_empty; exact (dec.h₂ i₁ b₂).compact_support)
  have hSout_sub_T : S_out_h2 ⊆ T6.tower.support :=
    union_subset (union_subset (union_subset (s2p2_r1_sub dec)
      (iUnion_subset fun b₁ => by split_ifs; exact empty_subset _; exact s2p2_h1_sub dec b₁))
      ((s2p2_r2_sub_h1 dec i₁).trans (s2p2_h1_sub dec i₁)))
      (iUnion_subset fun b₂ => by split_ifs; exact empty_subset _; exact (s2p2_h2_sub_h1 dec i₁ b₂).trans (s2p2_h1_sub dec i₁))
  let K_out_h2 : Set M := T6.Φ '' (S_out_h2 ∪ T6.L) ∪ range T6.collar.collarMap
  have hKout_cpt : IsCompact K_out_h2 :=
    ((hSout_cpt.union T6.compactL).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((union_subset_union_left _ hSout_sub_T).trans T6.base_sub))).union
      (isCompact_range T6.collar.isEmbedding.continuous)
  have hKout_disj_h2Int : Disjoint K_out_h2 (T6.Φ '' (dec.h₂ i₁ i₂).interiorSupport) := by
    rw [disjoint_left]; rintro _ (⟨z, hzS | hzL, rfl⟩ | hzCol) ⟨x, hxInt, hEq⟩
    · have hzx := T6.injective (hT_sub_W (hSout_sub_T hzS)) (hT_sub_W (hh2_sub_T (Tower.nostrict _ hxInt))) hEq.symm
      subst hzx
      have hxH1 : z ∈ (dec.h₁ i₁).interiorSupport :=
        (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))) hxInt
      rcases hzS with ((h1 | hb1) | h2) | hb2
      · exact disjoint_left.mp (ha₁.interior_disjoint i₁) hxH1 h1
      · rcases mem_iUnion.mp hb1 with ⟨b₁, hm⟩
        by_cases h : b₁ = i₁
        · simp only [h, ↓reduceIte] at hm; exact hm
        · simp only [h, ↓reduceIte] at hm; exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm h)) hxH1 hm
      · exact disjoint_left.mp (ha₂.interior_disjoint i₂) hxInt h2
      · rcases mem_iUnion.mp hb2 with ⟨b₂, hm⟩
        by_cases h : b₂ = i₂
        · simp only [h, ↓reduceIte] at hm; exact hm
        · simp only [h, ↓reduceIte] at hm; exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm h)) hxInt hm
    · exact disjoint_left.mp (hCol_l i₁) (Or.inr ⟨z, hzL, rfl⟩) ⟨x, s2p2_h2_sub_h1 dec i₁ i₂ (Tower.nostrict _ hxInt), hEq⟩
    · exact disjoint_left.mp (hCol_l i₁) (Or.inl hzCol) ⟨x, s2p2_h2_sub_h1 dec i₁ i₂ (Tower.nostrict _ hxInt), hEq⟩
  let Z_2 : Set M := OG.obstacleWExt ∪ K_prot ∪ O_bdy ∪ range G.disc.disc.core ∪ K_out_h2
  have hclZ2_eq : closure Z_2 = OG.obstacleWExt ∪ K_prot ∪ closure O_bdy ∪ range G.disc.disc.core ∪ K_out_h2 := by
    simp only [Z_2, closure_union, OG.isClosed_obstacleWExt.closure_eq, hKprot_cl.closure_eq,
      (isCompact_range G.disc.disc.core.continuous).isClosed.closure_eq, hKout_cpt.isClosed.closure_eq]
  have hAct_sub_h2Int : p1bStep2_towerActiveAboveRoot (dec.h₂ i₁ i₂) ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    s2p2_activeAboveRoot_sub_interior (ha₂.sub i₂)
  have hZ2_disj_act : Disjoint (closure Z_2) (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₂ i₁ i₂)) := by
    rw [hclZ2_eq, disjoint_left]; rintro _ ((((hO | hK) | hOb) | hG) | hOut) ⟨x, hxAct, hEq⟩
    · exact H5.U_sub_ext l (T6.image_sub ⟨x, hT_sub_W (hh2_sub_T (Tower.nostrict _ (hAct_sub_h2Int hxAct))), hEq⟩) hO
    · exact disjoint_left.mp hKprot_disj_act hK ⟨x, hxAct, hEq⟩
    · exact disjoint_left.mp hObdy_disj hOb (Or.inl (Or.inl ⟨x, Or.inl (hh2_sub_T (Tower.nostrict _ (hAct_sub_h2Int hxAct))), hEq⟩))
    · rcases hG with ⟨u, huEq⟩
      by_cases hu : ‖u.1‖ < 1
      · exact hG_open_own u.1 hu (by change discCoreMap4D G.disc.disc u.1 ∈ _; rw [discCoreMap4D_eq_core G.disc.disc u, huEq, ← hEq]; exact Or.inl ⟨x, Or.inl (hh2_sub_T (Tower.nostrict _ (hAct_sub_h2Int hxAct))), rfl⟩)
      · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
        have hGmem : T6.Φ x ∈ T6.Φ '' (T6.tower.terminalBoundary s).support := by
          rw [← hG_bdy_eq]; exact ⟨u, hu1, huEq.trans hEq.symm⟩
        obtain ⟨y, hyB, hyEq⟩ := hGmem
        have hyx := T6.injective (hT_sub_W (T6.tower.outlet_subset s hyB)) (hT_sub_W (hh2_sub_T (Tower.nostrict _ (hAct_sub_h2Int hxAct))))
          hyEq
        -- `y ∈ (r₆.outgoingBoundary o_s.1).support` = terminal boundary of `dec.h₂ i₁ i₂`, disjoint from `activeAboveRoot`!
        let t_sub6 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₆ i₁ i₂ i₃ i₄ i₅)).symm
            ⟨o_s, Equiv.cast (congrArg Tower.Terminal (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o_s)).symm PUnit.unit⟩
        let t_sub5 : (dec.h₄ i₁ i₂ i₃ i₄).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₅ i₁ i₂ i₃ i₄)).symm ⟨i₅, t_sub6⟩
        let t_sub4 : (dec.h₃ i₁ i₂ i₃).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₄ i₁ i₂ i₃)).symm ⟨i₄, t_sub5⟩
        let t_sub3 : (dec.h₂ i₁ i₂).Terminal :=
          Equiv.cast (congrArg Tower.Terminal (dec.eq₃ i₁ i₂)).symm ⟨i₃, t_sub4⟩
        have hcast_b : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (u' : T₂.Terminal),
            T₁.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e).symm u') = T₂.terminalBoundary u' := by
          rintro _ _ rfl _; rfl
        have hcast_att : ∀ {T₁ : Tower} {m : StageType} {r' : TowerStage m} {h' : r'.Outlet → Tower}
            (e : T₁ = Tower.attach r' h') (i' : r'.Outlet) (u' : (h' i').Terminal),
            T₁.terminalBoundary (Equiv.cast (congrArg Tower.Terminal e).symm ⟨i', u'⟩) = (h' i').terminalBoundary u' := by
          rintro _ _ _ _ rfl _ _; rfl
        have ht3_supp : ((dec.h₂ i₁ i₂).terminalBoundary t_sub3).support = (T6.tower.terminalBoundary s).support := by
          rw [hcast_att (dec.eq₃ i₁ i₂) i₃ t_sub4, hcast_att (dec.eq₄ i₁ i₂ i₃) i₄ t_sub5,
            hcast_att (dec.eq₅ i₁ i₂ i₃ i₄) i₅ t_sub6, hcast_att (dec.eq₆ i₁ i₂ i₃ i₄ i₅) o_s _,
            hcast_b (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o_s) PUnit.unit]
          change (dec.h₆ i₁ i₂ i₃ i₄ i₅ o_s).attachingBoundary.support = _
          rw [(ha₆.entry o_s).framedCircle_image_eq, htb_supp]
          have h1 := p1bStep3_stage6_outletCircle_eq_outgoing dec ⟨i₁, i₂, i₃, i₄, i₅⟩ o_s
          dsimp only [SixLevelTowerDecomp.stage6] at h1; rw [h1]
          exact congrArg (fun q => (r₆.surface.outgoingBoundary q).support) (Prod.ext rfl (hFree_second o_s.2).symm)
        exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot (ha₂.sub i₂) t_sub3)
          (ht3_supp.symm ▸ hyB) (hyx ▸ hxAct)
    · exact disjoint_left.mp hKout_disj_h2Int hOut ⟨x, hAct_sub_h2Int hxAct, hEq⟩
  have hX_disj_above : Disjoint X_keep (T6.Φ '' p1bStep2_towerAboveRoot (dec.h₂ i₁ i₂)) :=
    hX_disj_base.mono_right (by
      rintro _ ⟨x, hx, rfl⟩
      exact Or.inl ⟨x, Or.inl (hh2_sub_T (Tower.nostrict _ (p1bStep2_towerAboveRoot_sub_interior (ha₂.sub i₂) hx))), rfl⟩)
  obtain ⟨Φ₂, C₂, O_X2, _, hOX2_o, hXk2_OX2, hΦ₂_out, hΦ₂_Z2, hΦ₂_OX2, hFr₂, hFr₂_s, hCo₂, hCo₂_pt,
      hGen₂, hsi₂, hgerm₂, hC2_disj_above, hGood_r3_2, _, _, _, _⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient T6.openW T6.smooth T6.injective T6.regular
      (dec.h₂ i₁ i₂) r₃ (dec.h₃ i₁ i₂) (dec.eq₃ i₁ i₂) (ha₂.sub i₂) (hh2_sub_T.trans hT_sub_W)
      C₁ hΩW_open hΩW_h2 hObdy_open hObdy_bdy
      (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      hZ2_disj_act hX_fin hX_disj_above hGen₁ hGood_h2
  have hC2_open_sub : C₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ Ω_sub1E ∪ Ω_W := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hΩ2 : C₂.disc.framing p ∈ Ω_W
    · exact Or.inr hΩ2
    · obtain ⟨_, ⟨q₁, rfl⟩, hq₁⟩ := hFr₂ ▸ mem_range_self p
      by_cases hq₁Ω : C₁.disc.framing q₁ ∈ Ω_W
      · exfalso; apply hΩ2; by_contra hnot
        exact (hq₁.symm ▸ hnot) ((Φ₂.injective (hΦ₂_out _ (hq₁.symm ▸ hnot))).symm ▸ hq₁Ω)
      · have hEq1 : C₂.disc.framing p = C₁.disc.framing q₁ := hq₁.symm.trans (hΦ₂_out _ hq₁Ω)
        by_cases hΩ1 : C₁.disc.framing q₁ ∈ Ω_sub1E
        · exact Or.inl (Or.inr (hEq1 ▸ hΩ1))
        · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hFr₁ ▸ mem_range_self q₁
          by_cases hqΩ : C.disc.framing q ∈ Ω_sub1E
          · exfalso; apply hΩ1; by_contra hnot
            exact (hq.symm ▸ hnot) ((Φ₁.injective (hΦ₁_out _ (hq.symm ▸ hnot))).symm ▸ hqΩ)
          · have hEq0 : C₂.disc.framing p = C.disc.framing q := hEq1.trans (hq.symm.trans (hΦ₁_out _ hqΩ))
            by_cases hqo : (q.1 : Euc2) ∈ OpenD2
            · exact Or.inl (Or.inl (hEq0.symm ▸ ⟨q, hqo, rfl⟩))
            · exfalso
              have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
              exact disjoint_left.mp C₂.open_disj_bdy ⟨p, hp, rfl⟩
                (hEq0.symm ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hC2_disj_G : Disjoint (range C₂.disc.core) (range G.disc.disc.core) := by
    rw [hCo₂, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyG
    exact disjoint_left.mp hC1_disj_G hyC ((Φ₂.injective (hΦ₂_Z2 _ (Or.inl (Or.inr hyG))).symm) ▸ hyG)
  have hC2_disj_base_sdiff : Disjoint (range C₂.disc.core) (T6.baseCarrier \ T6.Φ '' r₃.surface.image) := by
    rw [disjoint_left]; intro y hyC2 ⟨hyB, hyNR⟩
    have hBase_cov : T6.baseCarrier ⊆ K_out_h2 ∪ T6.Φ '' r₃.surface.image ∪ T6.Φ '' p1bStep2_towerAboveRoot (dec.h₂ i₁ i₂) := by
      rintro z (⟨w, hwT | hwL, rfl⟩ | hzCol)
      · rw [congrArg Tower.support dec.eq₁, Tower.support] at hwT
        rcases hwT with h1 | hm1
        · exact Or.inl (Or.inl (Or.inl ⟨w, Or.inl (Or.inl (Or.inl (Or.inl h1))), rfl⟩))
        · rcases mem_iUnion.mp hm1 with ⟨b₁, hb₁⟩
          by_cases h1 : b₁ = i₁
          · subst h1; rw [congrArg Tower.support (dec.eq₂ b₁), Tower.support] at hb₁
            rcases hb₁ with h2 | hm2
            · exact Or.inl (Or.inl (Or.inl ⟨w, Or.inl (Or.inl (Or.inr h2)), rfl⟩))
            · rcases mem_iUnion.mp hm2 with ⟨b₂, hb₂⟩
              by_cases h2 : b₂ = i₂
              · subst h2; rw [dec.eq₃ b₁ b₂, p1bStep2_towerAboveRoot_support_eq] at hb₂
                rcases hb₂ with h3 | hAb
                · exact Or.inl (Or.inr ⟨w, h3, rfl⟩)
                · exact Or.inr ⟨w, (dec.eq₃ b₁ b₂).symm ▸ hAb, rfl⟩
              · exact Or.inl (Or.inl (Or.inl ⟨w, Or.inl (Or.inr (mem_iUnion.mpr ⟨b₂, by simp only [h2, ↓reduceIte]; exact hb₂⟩)), rfl⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨w, Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨b₁, by simp only [h1, ↓reduceIte]; exact hb₁⟩)))), rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨w, Or.inr hwL, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr hzCol))
    rcases hBase_cov hyB with (hOut | hR3) | hAb
    · rw [hCo₂] at hyC2; rcases hyC2 with ⟨y₁, hy₁, rfl⟩
      have hfix := hΦ₂_Z2 _ (Or.inr hOut)
      have hy₁Out : y₁ ∈ K_out_h2 := (Φ₂.injective hfix.symm) ▸ hOut
      have hKout_sub_Krest1 : K_out_h2 ⊆ K_rest1 := by
        refine union_subset_union_left _ (image_mono (union_subset_union_left _ (fun z hz => ⟨hSout_sub_T hz, fun hInt => ?_⟩)))
        exact disjoint_left.mp hKout_disj_h2Int (Or.inl ⟨z, Or.inl hz, rfl⟩) ⟨z, hst_i2 hInt, rfl⟩
      exact disjoint_left.mp hC1_disj_Krest1_nonR3 hy₁ ⟨hKout_sub_Krest1 hy₁Out, (Φ₂.injective hfix.symm) ▸ hyNR⟩
    · exact hyNR hR3
    · exact disjoint_left.mp hC2_disj_above hyC2 hAb
  refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
    subset_inter (subset_union_left.trans hXk1_OX1) (subset_union_left.trans hXk2_OX2),
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x (fun h => hx (Or.inl h)), hΦ₂_out x (fun h => hx (Or.inr h))],
    fun x hx => by
      change Φ₂ (Φ₁ x) = x
      rcases hx with (hK | hOb) | hO
      · rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inr hK)))), hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inr hK))))]
      · rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inr hOb))), hΦ₂_Z2 x (Or.inl (Or.inl (Or.inr hOb)))]
      · rw [hΦ₁_Z1 x (Or.inl (Or.inl (Or.inl (Or.inl hO)))), hΦ₂_Z2 x (Or.inl (Or.inl (Or.inl (Or.inl hO))))],
    fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
    by rw [hFr₂, hFr₁, ← image_comp]; rfl,
    hFr₂_s.trans (union_subset (hFr₁_s.trans subset_union_left) subset_union_right),
    hC2_open_sub,
    by rw [hCo₂, hCo₁, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
    hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, hC2_disj_G, hC2_disj_base_sdiff, hGood_r3_2⟩

end SlideAndPushRich

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s1_02A1_slide_and_clear_r3_avoid_extra
#print axioms Poincare4DModern.Core.s1_02A1_activeAboveRoot_h2_subset
#print axioms Poincare4DModern.Core.s1_02A1_push_one_cap7_to_r3_rich
