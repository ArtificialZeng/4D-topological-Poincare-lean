import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_01A_DetourAndHorizSlice4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03B_CoreAvoidExtTMinus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_01_GenPosAndHopHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 2B1: Collar Germ Restore, Multi-Slot Height `3→2` Split + Push-Off + `F₇⁺` Contraction, & On-Demand Lemma 18.2 Surface Dual-Sphere Packaging
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D`)

Provides the self-contained BKKPR Prop. 18.1 Half-2 finish engines inside a private open room `Ω_dual`:
1. **`p1bStep3_p181_height2_capsCarrier_disj_bdy`**: for any height-2 `SmoothModelGrope4D b 2`,
   `Disjoint G.capsCarrier (Set.range b.map)`.
2. **`p1bStep3_p181_restore_subDisc0_collar_germ`**: restores ANY `Δ : SmoothCap4D (b.subDisc 0 ρ)`
   matching `(G.subGrope 0 ρ).1.stage.baseMap` on `{r_col ≤ ‖p.1‖}` (with ZERO extra hypothesis against
   the outer `b`!) via `p1bStep3_exists_normalContraction` to a `SmoothCap4D b'` with:
   - **IDENTICAL `core`** and `discCoreMap4D` on `OpenD2` (hence identical double points, transverse
     signs, triple-free, and `discSelfInterSignSum = 0`),
   - **EXACT outer collar germ** `(F.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
     (G.stage.baseMap ∘ complexTwoToEuc4CLE_A8)`!
3. **`p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus`**: given an exterior height-3
   grope `(T_ext, D_ext)` and a finite family of pairwise-disjoint height-2 `(+)`-side gropes `G_out t`
   inside `Ω_dual \ Z_bad`, plus any slot count `M_slots : ℕ`:
   - shrinks each `G_out t` to `G_keep t` off `T_ext.carrier ∪ range D_ext.framing`,
   - simultaneously splits `T_ext` into `M_slots` **strictly pairwise-disjoint height-2 capped gropes**
     `(T_ext2 q, D_ext2 q)` (`q : Fin M_slots`, `D_ext2 q = D_ext.subCap (α_h q) ρ_h`) while pushing
     ALL Stage-8 leaf caps of ALL `G_keep t` off `⋃ q, (T_ext2 q).carrier` (`p1bStep3_symContract_seq_pushOff_4d`),
   - contracts the pushed `G_push` (`p1bStep3_height2_family_balanced_contract`) into pairwise-disjoint
     balanced caps and restores exact outer collar germs (`p1bStep3_p181_restore_subDisc0_collar_germ`),
     yielding `F_cap t` completely disjoint from `⋃ q, ((T_ext2 q).carrier ∪ range (D_ext2 q).framing)`!
4. **`p1bStep3_p181_slot_split_surfaceDualSpheres`**: given ONE height-2 slot `(T_ext2, D_ext2)` with
   `D_ext2.core = (D_ext.subCap α_slot ρ_slot).core`, ANY closed `K_avoid_cur` disjoint from
   `T_ext2.carrier ∪ range D_ext2.framing` and the Stage-3 collar core of `S_B`, and ANY `N : ℕ`:
   - splits `(T_ext2, D_ext2)` via `p1bStep3A_lemma18_2_split_height0_avoid_ZT` into `N` pairwise-disjoint
     balanced height-0 dual spheres `(Δ0 r, M0 r)`,
   - builds `F_patch` via `p1bStep3_sub1E_build_flatPatch_on_collar` avoiding `K_avoid_cur`,
   - packages **`P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt r₃_surf T6.Φ Ω_dual K_avoid_cur N`**!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Height-2 Cap-Boundary Disjointness & Exact Collar-Germ Restoration -/

section CollarRestore

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Every leaf cap of a height-2 smooth model grope `G : SmoothModelGrope4D b 2` is disjoint from
the root attaching boundary `Set.range b.map`. -/
lemma p1bStep3_p181_height2_capsCarrier_disj_bdy {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) :
    Disjoint G.capsCarrier (Set.range b.map) := by
  have h1 : ∀ {b1 : FramedDiskBoundary M K} (H : SmoothModelGrope4D b1 1),
      Disjoint (SmoothModelGrope4D.openCapsCarrier H) G.bodyCarrier →
      SmoothModelGrope4D.bodyCarrier H ∩ G.stage.toThickened.thickening = Set.range b1.map →
      Disjoint (Set.range b1.map) (Set.range b.map) →
      Disjoint (SmoothModelGrope4D.capsCarrier H) (Set.range b.map) := by
    intro b1 H hOpen hInter hBdy
    rw [Set.disjoint_left]
    intro y hyC hyb
    have hy_cap : (∃ (l : Fin H.stage.toThickened.genus) (p : StandardHandle), (H.childA l).disc.framing p = y) ∨
        (∃ (l : Fin H.stage.toThickened.genus) (p : StandardHandle), (H.childB l).disc.framing p = y) := by
      rcases hyC with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, ⟨p, hp⟩⟩; exact Or.inl ⟨l, p, hp⟩
      · rcases mem_iUnion.mp hB with ⟨l, ⟨p, hp⟩⟩; exact Or.inr ⟨l, p, hp⟩
    rcases hy_cap with ⟨l, p, rfl⟩ | ⟨l, p, rfl⟩
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hOpen
          (Or.inl (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
          (SmoothModelGrope4D.bdry_subset_bodyCarrier G hyb)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem_bA : (H.childA l).disc.framing p ∈ Set.range (H.stage.toThickened.basisA l).map :=
          ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((H.childA l).disc.agrees_boundary _).symm⟩
        have hmem_H : (H.childA l).disc.framing p ∈ SmoothModelGrope4D.bodyCarrier H :=
          Or.inl (Or.inl (H.stage.toThickened.basisA_subset l hmem_bA))
        have hmem_b1 : (H.childA l).disc.framing p ∈ Set.range b1.map :=
          hInter ▸ ⟨hmem_H, G.stage.toThickened.bdry_subset hyb⟩
        exact Set.disjoint_left.mp hBdy hmem_b1 hyb
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hOpen
          (Or.inr (mem_iUnion.mpr ⟨l, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
          (SmoothModelGrope4D.bdry_subset_bodyCarrier G hyb)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem_bB : (H.childB l).disc.framing p ∈ Set.range (H.stage.toThickened.basisB l).map :=
          ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((H.childB l).disc.agrees_boundary _).symm⟩
        have hmem_H : (H.childB l).disc.framing p ∈ SmoothModelGrope4D.bodyCarrier H :=
          Or.inl (Or.inl (H.stage.toThickened.basisB_subset l hmem_bB))
        have hmem_b1 : (H.childB l).disc.framing p ∈ Set.range b1.map :=
          hInter ▸ ⟨hmem_H, G.stage.toThickened.bdry_subset hyb⟩
        exact Set.disjoint_left.mp hBdy hmem_b1 hyb
  refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) (disjoint_iUnion_left.mpr fun j => ?_)
  · exact h1 (G.childA j) (G.child_openCaps_disj_body (Sum.inl j)) (G.childA_inter_stage j)
      ((G.stage.torus_disjoint_bdry j).mono_left ((G.stage.basisA_subset_bdry j).trans sdiff_subset))
  · exact h1 (G.childB j) (G.child_openCaps_disj_body (Sum.inr j)) (G.childB_inter_stage j)
      ((G.stage.torus_disjoint_bdry j).mono_left ((G.stage.basisB_subset_bdry j).trans sdiff_subset))

private lemma p181_grope2_subGrope0_leaf_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hα0 : |(0 : ℝ)| ≤ gropeShiftBound 2) :
    let G_k := (G.subGrope hα0 hρ0 hρ32).1
    ∀ (j : Fin G.stage.toThickened.genus),
      (∀ (l : Fin (G.childA j).stage.toThickened.genus) (u : Euc2),
        discCoreMap4D ((G_k.childA j).childA l).disc u = discCoreMap4D ((G.childA j).childA l).disc u) ∧
      (∀ (l : Fin (G.childA j).stage.toThickened.genus) (u : Euc2),
        discCoreMap4D ((G_k.childA j).childB l).disc u = discCoreMap4D ((G.childA j).childB l).disc u) ∧
      (∀ (l : Fin (G.childB j).stage.toThickened.genus) (u : Euc2),
        discCoreMap4D ((G_k.childB j).childA l).disc u = discCoreMap4D ((G.childB j).childA l).disc u) ∧
      (∀ (l : Fin (G.childB j).stage.toThickened.genus) (u : Euc2),
        discCoreMap4D ((G_k.childB j).childB l).disc u = discCoreMap4D ((G.childB j).childB l).disc u) := by
  have hsubCap_core : ∀ {b' : FramedDiskBoundary M K} (C : SmoothCap4D b')
      {α : ℝ} (hα : |α| ≤ 1 / 16) (hα_eq : α = 0) (u : Euc2),
      discCoreMap4D (C.subCap hα hρ0 hρ32).disc u = discCoreMap4D C.disc u := by
    intro b' C α hα hα_eq u
    subst hα_eq
    change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
      WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 0,
        Real.sin 0 + ρ * (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 1])) =
      C.disc.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; apply congrArg euc2ProdToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  intro G_k j
  refine ⟨fun l u => hsubCap_core _ _ (by simp) u,
    fun l u => hsubCap_core _ _ (by simp) u,
    fun l u => hsubCap_core _ _ (by simp) u,
    fun l u => hsubCap_core _ _ (by simp) u⟩

set_option maxHeartbeats 1600000 in
/-- **Exact Collar-Germ Restoration (`p1bStep3_p181_restore_subDisc0_collar_germ`)**:
Given a height-2 grope `G : SmoothModelGrope4D b 2`, a scale `ρ ∈ (0, 1/32]`, and ANY smooth cap
`Δ : SmoothCap4D (b.subDisc 0 ρ)` matching `(G.subGrope 0 ρ).1.stage.baseMap` on `{r_col ≤ ‖p.1‖}`,
applies `p1bStep3_exists_normalContraction (δ := ρ / 2)` on the normal fiber so that:
- `F : SmoothCap4D b'` uses a sub-boundary `b'` strictly inside `b.subDisc 0 ρ` (requiring ZERO
  disjointness hypothesis against the larger outer `b`!),
- `F` has **IDENTICAL `core`** (`∀ u : ClosedD2, F.disc.core u = Δ.disc.core u`) and identical
  `discCoreMap4D` on `OpenD2` (hence identical double points, transverse signs, triple-free, and
  `discSelfInterSignSum = 0`!),
- `F` has **EXACT outer collar germ** `(F.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
  (G.stage.baseMap ∘ complexTwoToEuc4CLE_A8)`! -/
theorem p1bStep3_p181_restore_subDisc0_collar_germ {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (hα0_2 : |(0 : ℝ)| ≤ gropeShiftBound 2)
    (hα0_16 : |(0 : ℝ)| ≤ 1 / 16)
    (Δ : SmoothCap4D (b.subDisc hα0_16 hρ0 hρ32))
    {r_col : ℝ} (hr_col : r_col < 1)
    (hΔ_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      Δ.disc.framing p = (G.subGrope hα0_2 hρ0 hρ32).1.stage.baseMap (handleToEuc4 p)) :
    ∃ (b' : FramedDiskBoundary M K) (F : SmoothCap4D b'),
      (∀ u : ClosedD2, F.disc.core u = Δ.disc.core u) ∧
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D F.disc u = discCoreMap4D Δ.disc u) ∧
      ((F.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (G.stage.baseMap ∘ complexTwoToEuc4CLE_A8)) := by
  classical
  -- Step 1: Smooth global normal contraction `φ : Euc2 → Euc2` fixing `‖v‖ < a` and mapping `ClosedD2 → closedBall 0 (ρ/2)`.
  obtain ⟨φ, a_φ, haφ0, hφ_cd, hφ_inj, hφ_bij, hφ_id, hφ_le_norm, hφ_le_half⟩ :=
    p1bStep3_exists_normalContraction (δ := ρ / 2) (by positivity) (by linarith)
  have hφ_zero : φ 0 = 0 := hφ_id 0 (by rw [norm_zero]; exact haφ0)
  have hφ_pre_open : IsOpen (φ ⁻¹' ball (0 : Euc2) ρ) := isOpen_ball.preimage hφ_cd.continuous
  have hφ_pre_sub : closedBall (0 : Euc2) 1 ⊆ φ ⁻¹' ball (0 : Euc2) ρ := fun v hv =>
    mem_ball_zero_iff.mpr ((hφ_le_half v (mem_closedBall_zero_iff.mp hv)).trans_lt (by linarith))
  obtain ⟨ε_v, hεv0, hεv_sub⟩ := (isCompact_closedBall (0 : Euc2) 1).exists_thickening_subset_open hφ_pre_open hφ_pre_sub
  have hφ_ext_lt : ∀ w : Euc2, ‖w‖ ≤ 1 + ε_v / 2 → ‖φ w‖ < ρ := fun w hw => by
    let w_c : Euc2 := if ‖w‖ ≤ 1 then w else (1 / ‖w‖) • w
    have hwc_in : w_c ∈ closedBall (0 : Euc2) 1 := by
      dsimp only [w_c]; split_ifs with h1
      · exact mem_closedBall_zero_iff.mpr h1
      · have hwp : 0 < ‖w‖ := by linarith [not_le.mp h1]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
          inv_mul_cancel₀ hwp.ne']
    have hdw : dist w w_c < ε_v := by
      rw [dist_eq_norm]; dsimp only [w_c]; split_ifs with h1
      · rw [sub_self, norm_zero]; exact hεv0
      · push Not at h1
        have hsub : w - (1 / ‖w‖) • w = (1 - 1 / ‖w‖) • w := by rw [sub_smul, one_smul]
        have hpos : 0 ≤ 1 - 1 / ‖w‖ := sub_nonneg.mpr (div_le_one_of_le₀ h1.le (by linarith))
        rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, one_div,
          inv_mul_cancel₀ (by linarith)]
        linarith
    exact mem_ball_zero_iff.mp (hεv_sub (Metric.mem_thickening_iff.mpr ⟨w_c, hwc_in, hdw⟩))
  -- Step 2: Compact outer annulus `K_ann ⊆ G.stage.baseOpenDom`.
  let r_a : ℝ := max r_col (7 / 8)
  have hra_col : r_col ≤ r_a := le_max_left _ _
  have hra_78 : (7 / 8 : ℝ) ≤ r_a := le_max_right _ _
  have hra_lt1 : r_a < 1 := max_lt hr_col (by norm_num)
  let r_a' : ℝ := (r_a + 1) / 2
  have hra_ra' : r_a < r_a' := by dsimp [r_a']; linarith
  have hra'_lt1 : r_a' < 1 := by dsimp [r_a']; linarith
  let K_ann : Set Euc4 :=
    {z : Euc4 | r_a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKann_cpt : IsCompact K_ann := by
    have hK_eq : K_ann = euc2ProdToEuc4 '' ({u : Euc2 | r_a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨euc4ToEuc2Prod z, ⟨⟨h1, h2⟩, mem_closedBall_zero_iff.mpr h3⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using mem_closedBall_zero_iff.mp h3⟩
    rw [hK_eq]
    have hA_cpt : IsCompact {u : Euc2 | r_a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
      (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
    exact (hA_cpt.prod (isCompact_closedBall (0 : Euc2) 1)).image contDiff_euc2ProdToEuc4.continuous
  have hKann_sub : K_ann ⊆ G.stage.baseOpenDom := by
    rintro z ⟨h1, h2, h3⟩
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3⟩)
    have hp_pb : p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
      p1bStep3_p181_norm_ge_half_in_puncturedDiscBase G.stage.genus_pos (by linarith)
    have hz_eq : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    exact G.stage.base_subset_dom ⟨p, hp_pb, hz_eq⟩
  obtain ⟨δ_th, hδth0, hδth_sub⟩ := hKann_cpt.exists_thickening_subset_open G.stage.isOpen_baseOpenDom hKann_sub
  let ε_s : ℝ := min (δ_th / 4) (min ((r_a' - r_a) / 4) (min (ε_v / 2) (1 / 8)))
  have hεs0 : 0 < ε_s := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hεs_th : 4 * ε_s ≤ δ_th := by have := min_le_left (δ_th / 4) (min ((r_a' - r_a) / 4) (min (ε_v / 2) (1 / 8))); linarith
  have hεs_ev : ε_s ≤ ε_v / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεs_8 : ε_s ≤ 1 / 8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmem_baseDom : ∀ u v : Euc2, r_a ≤ ‖u‖ → ‖u‖ ≤ 1 + ε_s → ‖v‖ ≤ 1 + ε_s →
      euc2ProdToEuc4 (u, v) ∈ G.stage.baseOpenDom := by
    intro u v hu_lo hu_hi hv_hi
    let u_c : Euc2 := if ‖u‖ ≤ 1 then u else (1 / ‖u‖) • u
    let v_c : Euc2 := if ‖v‖ ≤ 1 then v else (1 / ‖v‖) • v
    have huc_in : r_a ≤ ‖u_c‖ ∧ ‖u_c‖ ≤ 1 := by
      dsimp only [u_c]; split_ifs with h1
      · exact ⟨hu_lo, h1⟩
      · have hup : 0 < ‖u‖ := by linarith
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hup.ne']
        exact ⟨hra_lt1.le, le_rfl⟩
    have hvc_le : ‖v_c‖ ≤ 1 := by
      dsimp only [v_c]; split_ifs with h1
      · exact h1
      · have hvp : 0 < ‖v‖ := by linarith [not_le.mp h1]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hvp.ne']
    have hdu : ‖u - u_c‖ ≤ ε_s := by
      dsimp only [u_c]; split_ifs with h1
      · rw [sub_self, norm_zero]; exact hεs0.le
      · push Not at h1
        have hsub : u - (1 / ‖u‖) • u = (1 - 1 / ‖u‖) • u := by rw [sub_smul, one_smul]
        have hpos : 0 ≤ 1 - 1 / ‖u‖ := sub_nonneg.mpr (div_le_one_of_le₀ h1.le (by linarith))
        rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, one_div, inv_mul_cancel₀ (by linarith)]
        linarith
    have hdv : ‖v - v_c‖ ≤ ε_s := by
      dsimp only [v_c]; split_ifs with h1
      · rw [sub_self, norm_zero]; exact hεs0.le
      · push Not at h1
        have hsub : v - (1 / ‖v‖) • v = (1 - 1 / ‖v‖) • v := by rw [sub_smul, one_smul]
        have hpos : 0 ≤ 1 - 1 / ‖v‖ := sub_nonneg.mpr (div_le_one_of_le₀ h1.le (by linarith))
        rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, one_div, inv_mul_cancel₀ (by linarith)]
        linarith
    have hdist_lt : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u_c, v_c)) < δ_th := by
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le u v u_c v_c
      linarith
    exact hδth_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_c, v_c),
      ⟨by simpa using huc_in.1, by simpa using huc_in.2, by simpa using hvc_le⟩, hdist_lt⟩)
  -- Step 3: Smooth radial clamps `sq_u`, `sq_v` and glued map `F_ext`.
  let sq_u : Euc2 → Euc2 := fun u =>
    let s := p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖
    ((1 - s) + s * ((1 + ε_s) / ‖u‖)) • u
  let sq_v : Euc2 → Euc2 := fun v =>
    (1 - Real.smoothTransition ((‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2))) • v
  have hsqu_cd : ContDiffOn ℝ ∞ sq_u {u : Euc2 | 0 < ‖u‖} := by
    intro u hu
    have hne : u ≠ 0 := norm_pos_iff.mp hu
    have hnorm_cd : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖) u := contDiffAt_norm ℝ hne
    have hs_cd : ContDiffAt ℝ ∞ (fun w : Euc2 => p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖w‖) u :=
      (p1bStep3_p181_s01_contDiff _ _).contDiffAt.comp u hnorm_cd
    have hdiv_cd : ContDiffAt ℝ ∞ (fun w : Euc2 => (1 + ε_s) / ‖w‖) u :=
      contDiffAt_const.div hnorm_cd (ne_of_gt hu)
    exact (((contDiffAt_const.sub hs_cd).add (hs_cd.mul hdiv_cd)).smul contDiffAt_id).contDiffWithinAt
  have hsqu_id : ∀ u : Euc2, 0 < ‖u‖ → ‖u‖ ≤ 1 + ε_s / 2 → sq_u u = u := fun u _ hle => by
    dsimp only [sq_u]; rw [p1bStep3_p181_s01_zero (by linarith) hle]; simp
  have hsqu_norm : ∀ u : Euc2, r_a ≤ ‖u‖ → r_a ≤ ‖sq_u u‖ ∧ ‖sq_u u‖ ≤ 1 + ε_s := fun u hlo => by
    have hup : 0 < ‖u‖ := by linarith
    dsimp only [sq_u]
    set s := p1bStep3_p181_s01 (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hs := p1bStep3_p181_s01_mem_Icc (1 + ε_s / 2) (1 + ε_s) ‖u‖
    have hcoef : 0 ≤ (1 - s) + s * ((1 + ε_s) / ‖u‖) := add_nonneg (by linarith) (mul_nonneg hs.1 (by positivity))
    rw [norm_smul, Real.norm_of_nonneg hcoef, add_mul, mul_assoc, div_mul_cancel₀ _ hup.ne']
    constructor
    · nlinarith
    · by_cases hle : ‖u‖ ≤ 1 + ε_s
      · nlinarith
      · push Not at hle
        have hs1 : s = 1 := p1bStep3_p181_s01_one (by linarith) hle.le
        rw [hs1]; linarith
  have hsqv_cd : ContDiff ℝ ∞ sq_v := by
    unfold sq_v
    have hsq : ContDiff ℝ ∞ (fun v : Euc2 => ‖v‖ ^ 2) := by
      have : (fun v : Euc2 => ‖v‖ ^ 2) = fun v : Euc2 => (v 0) ^ 2 + (v 1) ^ 2 := funext euc2_norm_sq_expand
      rw [this]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const _))).smul contDiff_id
  have hsqv_id : ∀ v : Euc2, ‖v‖ ≤ 1 + ε_s / 2 → sq_v v = v := fun v hv => by
    unfold sq_v
    have hden : 0 < (1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2 := by nlinarith
    have hnum : ‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero, one_smul]
  have hsqv_bd : ∀ v : Euc2, ‖sq_v v‖ ≤ 1 + ε_s := fun v => by
    unfold sq_v
    by_cases hv : ‖v‖ ≤ 1 + ε_s
    · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      have h0 := Real.smoothTransition.nonneg ((‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2))
      nlinarith [norm_nonneg v]
    · push Not at hv
      have hden : 0 < (1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2 := by nlinarith
      have hge : 1 ≤ (‖v‖ ^ 2 - (1 + ε_s / 2) ^ 2) / ((1 + ε_s) ^ 2 - (1 + ε_s / 2) ^ 2) := by
        rw [one_le_div hden]; nlinarith [norm_nonneg v]
      rw [Real.smoothTransition.one_of_one_le hge, sub_self, zero_smul, norm_zero]; linarith
  have hφ_sqv_lt : ∀ v : Euc2, ‖φ (sq_v v)‖ < ρ := fun v =>
    hφ_ext_lt (sq_v v) ((hsqv_bd v).trans (by linarith))
  have hρinv_φ_sqv_le : ∀ v : Euc2, ‖ρ⁻¹ • φ (sq_v v)‖ ≤ 1 := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), inv_mul_le_iff₀ hρ0, mul_one]
    exact (hφ_sqv_lt v).le
  -- Sub-boundary `b'` strictly inside `b.subDisc 0 ρ`:
  have hρinv_φ_le : ∀ v : ClosedD2, ‖ρ⁻¹ • φ v.1‖ ≤ 1 := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), inv_mul_le_iff₀ hρ0, mul_one]
    exact (hφ_le_half v.1 (mem_closedBall_zero_iff.mp v.2)).trans (by linarith)
  let attMap : attachingRegion → attachingRegion := fun q =>
    ⟨(q.1.1, ⟨ρ⁻¹ • φ q.1.2.1, mem_closedBall_zero_iff.mpr (hρinv_φ_le q.1.2)⟩), q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    have hcont : Continuous attMap :=
      Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
        (Continuous.subtype_mk ((hφ_cd.continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).const_smul ρ⁻¹) _)) _
    have hinj : Function.Injective attMap := fun q₁ q₂ hEq => by
      have h1 : q₁.1.1 = q₂.1.1 := by simpa [attMap] using congrArg (fun q : attachingRegion => q.1.1) hEq
      have h2 : ρ⁻¹ • φ q₁.1.2.1 = ρ⁻¹ • φ q₂.1.2.1 := by
        simpa [attMap] using congrArg (fun q : attachingRegion => q.1.2.1) hEq
      have h3 : q₁.1.2 = q₂.1.2 := Subtype.ext (hφ_inj (smul_right_injective Euc2 (inv_ne_zero hρ0.ne') h2))
      exact Subtype.ext (Prod.ext h1 h3)
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  let b' : FramedDiskBoundary M K :=
    { map := (b.subDisc hα0_16 hρ0 hρ32).map ∘ attMap
      isEmbedding := (b.subDisc hα0_16 hρ0 hρ32).isEmbedding.comp hatt_emb
      disjoint_obstacle := (b.subDisc hα0_16 hρ0 hρ32).disjoint_obstacle.mono_left (range_comp_subset_range _ _) }
  have hb'_eq_base : ∀ q : attachingRegion,
      b'.map q = G.stage.baseMap (euc2ProdToEuc4 (q.1.1.1, φ q.1.2.1)) := fun q => by
    change (b.subDisc hα0_16 hρ0 hρ32).map (attMap q) = _
    rw [← (G.subGrope hα0_2 hρ0 hρ32).1.stage.agrees_b (attMap q)]
    change G.stage.baseMap (baseStripMap4D 0 ρ (euc2ProdToEuc4 (q.1.1.1, ρ⁻¹ • φ q.1.2.1))) = _
    congr 1; unfold baseStripMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [normalStripBlendMap_eq_affine (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [Real.sin_zero, hρ0.ne']
  -- Glued map `F_ext`:
  let F_in : Euc4 → M := fun z =>
    Δ.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ⁻¹ • φ (sq_v (euc4ToEuc2Prod z).2)))
  let F_out : Euc4 → M := fun z =>
    G.stage.baseMap (euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod z).1, φ (sq_v (euc4ToEuc2Prod z).2)))
  let F_ext : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_a' then F_in z else F_out z
  have hAgree_overlap : ∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_a' →
      F_in z = F_out z := by
    intro z hlo hhi
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hsqu : sq_u u = u := hsqu_id u (by linarith) (by linarith)
    let p_h : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨ρ⁻¹ • φ (sq_v v), mem_closedBall_zero_iff.mpr (hρinv_φ_sqv_le v)⟩)
    have h1 : F_in z = Δ.disc.framing p_h := by dsimp only [F_in, p_h]; exact Δ.disc.extMap_eq p_h
    rw [h1, hΔ_col p_h (by dsimp [p_h]; linarith)]
    change G.stage.baseMap (baseStripMap4D 0 ρ (euc2ProdToEuc4 (u, ρ⁻¹ • φ (sq_v v)))) =
      G.stage.baseMap (euc2ProdToEuc4 (sq_u u, φ (sq_v v)))
    rw [hsqu]; congr 1
    unfold baseStripMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [normalStripBlendMap_eq_affine (by linarith)]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [Real.sin_zero, hρ0.ne']
  have hFin_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in := by
    have hmap : ContDiff ℝ ∞ (fun z : Euc4 =>
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ⁻¹ • φ (sq_v (euc4ToEuc2Prod z).2))) :=
      contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((hφ_cd.comp (hsqv_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).const_smul ρ⁻¹))
    exact Δ.disc.contMDiff_extMap.comp hmap.contMDiff
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out {z : Euc4 | r_a < ‖(euc4ToEuc2Prod z).1‖} := by
    intro z hz
    have hlo : r_a < ‖(euc4ToEuc2Prod z).1‖ := hz
    have hup : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have hsq_bd := hsqu_norm (euc4ToEuc2Prod z).1 hlo.le
    have h1_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => sq_u (euc4ToEuc2Prod w).1) z :=
      ContDiffAt.comp (g := sq_u) (f := fun w : Euc4 => (euc4ToEuc2Prod w).1) z
        (hsqu_cd.contDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hup))
        ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt)
    have h3_cd : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        euc2ProdToEuc4 (sq_u (euc4ToEuc2Prod w).1, φ (sq_v (euc4ToEuc2Prod w).2))) z :=
      contDiff_euc2ProdToEuc4.contDiffAt.comp z
        (h1_cd.prodMk ((hφ_cd.comp (hsqv_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).contDiffAt))
    have hv_bd : ‖φ (sq_v (euc4ToEuc2Prod z).2)‖ ≤ 1 + ε_s :=
      (hφ_le_norm _).trans (hsqv_bd (euc4ToEuc2Prod z).2)
    have hdom := hmem_baseDom _ _ hsq_bd.1 hsq_bd.2 hv_bd
    exact ((G.stage.contMDiffOn_baseMap.contMDiffAt (G.stage.isOpen_baseOpenDom.mem_nhds hdom)).comp z
      h3_cd.contMDiffAt).contMDiffWithinAt
  have hFext_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_ext := by
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < r_a'
    · have hEv : F_ext =ᶠ[𝓝 z] F_in := by
        filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous))
          continuous_const).mem_nhds hlt] with w hw
        dsimp only [F_ext]; split_ifs with hltw
        · rfl
        · exact absurd hw hltw
      exact (hFin_cd z).congr_of_eventuallyEq hEv
    · have hgt : r_a < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      have hEv : F_ext =ᶠ[𝓝 z] F_out := by
        filter_upwards [(isOpen_lt continuous_const
          (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous))).mem_nhds hgt] with w hw
        dsimp only [F_ext]; split_ifs with hltw
        · exact hAgree_overlap w hw.le hltw.le
        · rfl
      exact (hFout_cd.contMDiffAt ((isOpen_lt continuous_const
        (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous))).mem_nhds hgt)).congr_of_eventuallyEq hEv
  -- Check `bij_fderiv` at every `p : StandardHandle`:
  have hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)) := by
    intro p
    let z₀ : Euc4 := handleToEuc4 p
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_a'
    · let ψ_in : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ⁻¹ • φ (euc4ToEuc2Prod z).2)
      have hψ_cd : ContDiff ℝ ∞ ψ_in :=
        contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
          ((hφ_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).const_smul ρ⁻¹))
      have hψ_bij : Function.Bijective (fderiv ℝ ψ_in z₀) := by
        have hfd : HasFDerivAt ψ_in
            (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
              (((ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp (fderiv ℝ φ (euc4ToEuc2Prod z₀).2)).comp euc4SndCLM))) z₀ := by
          have h1 : HasFDerivAt (fun w : Euc4 => (euc4ToEuc2Prod w).1) euc4FstCLM z₀ := euc4FstCLM.hasFDerivAt
          have h2a : HasFDerivAt (fun w : Euc4 => φ (euc4ToEuc2Prod w).2)
              ((fderiv ℝ φ (euc4ToEuc2Prod z₀).2).comp euc4SndCLM) z₀ :=
            (hφ_cd.differentiable (by decide) _).hasFDerivAt.comp z₀ euc4SndCLM.hasFDerivAt
          have h2 : HasFDerivAt (fun w : Euc4 => ρ⁻¹ • φ (euc4ToEuc2Prod w).2)
              (((ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp (fderiv ℝ φ (euc4ToEuc2Prod z₀).2)).comp euc4SndCLM) z₀ := by
            convert h2a.const_smul ρ⁻¹ using 1
            ext x; simp
          exact euc2ProdToEuc4CLM.hasFDerivAt.comp z₀ (h1.prodMk h2)
        rw [hfd.fderiv]
        have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
            (((ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp (fderiv ℝ φ (euc4ToEuc2Prod z₀).2)).comp euc4SndCLM))) := by
          intro w₁ w₂ hw
          change euc2ProdToEuc4 ((euc4ToEuc2Prod w₁).1, ρ⁻¹ • fderiv ℝ φ (euc4ToEuc2Prod z₀).2 (euc4ToEuc2Prod w₁).2) =
            euc2ProdToEuc4 ((euc4ToEuc2Prod w₂).1, ρ⁻¹ • fderiv ℝ φ (euc4ToEuc2Prod z₀).2 (euc4ToEuc2Prod w₂).2) at hw
          have hpair := congrArg euc4ToEuc2Prod hw
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpair
          have h1 : (euc4ToEuc2Prod w₁).1 = (euc4ToEuc2Prod w₂).1 := by simpa using congrArg Prod.fst hpair
          have h2 : (euc4ToEuc2Prod w₁).2 = (euc4ToEuc2Prod w₂).2 :=
            (hφ_bij _).1 (smul_right_injective Euc2 (inv_ne_zero hρ0.ne') (by simpa using congrArg Prod.snd hpair))
          have := congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
          simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hEv : F_ext =ᶠ[𝓝 z₀] Δ.disc.extMap ∘ ψ_in := by
        have hOpen : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r_a' ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + ε_s / 2} :=
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
            (isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const)
        have hz₀_in : z₀ ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r_a' ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 + ε_s / 2} :=
          ⟨by simpa [z₀, handleToEuc4] using hlt,
           by simpa [z₀, handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩
        filter_upwards [hOpen.mem_nhds hz₀_in] with w hw
        simp only [F_ext, hw.1, ↓reduceIte]
        dsimp only [F_in, ψ_in, Function.comp_apply]; rw [hsqv_id _ hw.2.le]
      let p_h : StandardHandle := (p.1, ⟨ρ⁻¹ • φ p.2.1, mem_closedBall_zero_iff.mpr (hρinv_φ_le p.2)⟩)
      have hψ_z0 : ψ_in z₀ = handleToEuc4 p_h := by simp [ψ_in, z₀, p_h, handleToEuc4]
      have hpt : F_ext z₀ = Δ.disc.extMap (handleToEuc4 p_h) := by rw [hEv.self_of_nhds, Function.comp_apply, hψ_z0]
      rw [(hEv.fun_comp (chartAt Euc4 (F_ext z₀))).fderiv_eq]
      have h1_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_ext z₀) ∘ Δ.disc.extMap) (ψ_in z₀) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_ext z₀) ∘ Δ.disc.extMap) (ψ_in z₀) :=
          ((contMDiffOn_chart).contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (by rw [hψ_z0, ← hpt]; exact mem_chart_source Euc4 _))).comp _ Δ.disc.contMDiff_extMap.contMDiffAt
        exact contMDiffAt_iff_contDiffAt.mp hmd
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_ext z₀) ∘ Δ.disc.extMap) ∘ ψ_in) z₀)
      rw [fderiv_comp z₀ (h1_cd.differentiableAt (by simp)) (hψ_cd.differentiable (by decide) z₀), hψ_z0, hpt]
      exact (Δ.bij_fderiv p_h).comp hψ_bij
    · push Not at hlt
      let ψ_out : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ (euc4ToEuc2Prod z).2)
      have hψ_cd : ContDiff ℝ ∞ ψ_out :=
        contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
          (hφ_cd.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))
      have hψ_bij : Function.Bijective (fderiv ℝ ψ_out z₀) := by
        have hfd : HasFDerivAt ψ_out
            (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
              ((fderiv ℝ φ (euc4ToEuc2Prod z₀).2).comp euc4SndCLM))) z₀ := by
          have h1 : HasFDerivAt (fun w : Euc4 => (euc4ToEuc2Prod w).1) euc4FstCLM z₀ := euc4FstCLM.hasFDerivAt
          have h2 : HasFDerivAt (fun w : Euc4 => φ (euc4ToEuc2Prod w).2)
              ((fderiv ℝ φ (euc4ToEuc2Prod z₀).2).comp euc4SndCLM) z₀ :=
            (hφ_cd.differentiable (by decide) _).hasFDerivAt.comp z₀ euc4SndCLM.hasFDerivAt
          exact euc2ProdToEuc4CLM.hasFDerivAt.comp z₀ (h1.prodMk h2)
        rw [hfd.fderiv]
        have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
            ((fderiv ℝ φ (euc4ToEuc2Prod z₀).2).comp euc4SndCLM))) := by
          intro w₁ w₂ hw
          change euc2ProdToEuc4 ((euc4ToEuc2Prod w₁).1, fderiv ℝ φ (euc4ToEuc2Prod z₀).2 (euc4ToEuc2Prod w₁).2) =
            euc2ProdToEuc4 ((euc4ToEuc2Prod w₂).1, fderiv ℝ φ (euc4ToEuc2Prod z₀).2 (euc4ToEuc2Prod w₂).2) at hw
          have hpair := congrArg euc4ToEuc2Prod hw
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpair
          have h1 : (euc4ToEuc2Prod w₁).1 = (euc4ToEuc2Prod w₂).1 := by simpa using congrArg Prod.fst hpair
          have h2 : (euc4ToEuc2Prod w₁).2 = (euc4ToEuc2Prod w₂).2 := (hφ_bij _).1 (by simpa using congrArg Prod.snd hpair)
          have := congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
          simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      have hEv : F_ext =ᶠ[𝓝 z₀] G.stage.baseMap ∘ ψ_out := by
        have hOpen : IsOpen {z : Euc4 | r_a < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + ε_s / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ < 1 + ε_s / 2} :=
          (isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous))).inter
            ((isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
              (isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const))
        have hz₀_in : z₀ ∈ {z : Euc4 | r_a < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + ε_s / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ < 1 + ε_s / 2} :=
          ⟨by simpa [z₀, handleToEuc4] using lt_of_lt_of_le hra_ra' hlt,
           by simpa [z₀, handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
           by simpa [z₀, handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by linarith)⟩
        filter_upwards [hOpen.mem_nhds hz₀_in] with w ⟨h1, h2, h3⟩
        have hFout_w : F_out w = G.stage.baseMap (ψ_out w) := by
          dsimp only [F_out, ψ_out]; rw [hsqu_id _ (by linarith) h2.le, hsqv_id _ h3.le]
        dsimp only [F_ext]; split_ifs with hltw
        · exact (hAgree_overlap w h1.le hltw.le).trans hFout_w
        · exact hFout_w
      have hψ_dom : ψ_out z₀ ∈ G.stage.baseOpenDom := by
        dsimp only [ψ_out, z₀, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine hmem_baseDom p.1.1 (φ p.2.1) (by linarith)
          ((mem_closedBall_zero_iff.mp p.1.2).trans (by linarith))
          ((hφ_le_norm p.2.1).trans ((mem_closedBall_zero_iff.mp p.2.2).trans (by linarith)))
      have hpt : F_ext z₀ = G.stage.baseMap (ψ_out z₀) := hEv.self_of_nhds
      rw [(hEv.fun_comp (chartAt Euc4 (F_ext z₀))).fderiv_eq]
      have h1_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_ext z₀) ∘ G.stage.baseMap) (ψ_out z₀) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_ext z₀) ∘ G.stage.baseMap) (ψ_out z₀) :=
          (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (by rw [← hpt]; exact mem_chart_source Euc4 _))).comp _
            (G.stage.contMDiffOn_baseMap.contMDiffAt (G.stage.isOpen_baseOpenDom.mem_nhds hψ_dom))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_ext z₀) ∘ G.stage.baseMap) ∘ ψ_out) z₀)
      rw [fderiv_comp z₀ (h1_cd.differentiableAt (by simp)) (hψ_cd.differentiable (by decide) z₀), hpt]
      exact (G.stage.bij_fderiv_baseMap (ψ_out z₀) hψ_dom).comp hψ_bij
  -- Check `locally_injective` and `disjoint_K` for `F_disc`:
  have hF_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, InjOn (fun q : StandardHandle => F_ext (handleToEuc4 q)) U := by
    intro p
    have hbij := hF_bij p
    let f_loc : Euc4 → Euc4 := chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext
    have hcd : ContDiffAt ℝ ∞ f_loc (handleToEuc4 p) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_loc (handleToEuc4 p) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFext_cd (handleToEuc4 p))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hder : HasStrictFDerivAt f_loc
        (ContinuousLinearEquiv.ofBijective (fderiv ℝ f_loc (handleToEuc4 p))
          (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)).toContinuousLinearMap (handleToEuc4 p) :=
      (hcd.hasStrictFDerivAt_fderiv (by simp))
    let ph := hder.toOpenPartialHomeomorph f_loc
    have hp_src : handleToEuc4 p ∈ ph.source := hder.mem_toOpenPartialHomeomorph_source
    have hU_nhd : handleToEuc4 ⁻¹' ph.source ∈ 𝓝 p :=
      isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (ph.open_source.mem_nhds hp_src)
    refine ⟨handleToEuc4 ⁻¹' ph.source, hU_nhd, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hfEq : ph (handleToEuc4 q₁) = ph (handleToEuc4 q₂) := congrArg (chartAt Euc4 (F_ext (handleToEuc4 p))) hEq
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ hfEq)
  have hF_disj_K : Disjoint (Set.range fun p : StandardHandle => F_ext (handleToEuc4 p)) K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
    dsimp only [F_ext] at hyK; split_ifs at hyK with hlt
    · let p_h : StandardHandle := (p.1, ⟨ρ⁻¹ • φ p.2.1, mem_closedBall_zero_iff.mpr (hρinv_φ_le p.2)⟩)
      have h1 : F_in (handleToEuc4 p) = Δ.disc.framing p_h := by
        dsimp only [F_in, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqv_id _ (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
        exact Δ.disc.extMap_eq p_h
      exact Set.disjoint_left.mp Δ.disc.disjoint_K ⟨p_h, h1.symm⟩ hyK
    · push Not at hlt
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hlt; dsimp only at hlt
      have h1 : F_out (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 (p.1, ⟨φ p.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm p.2.1).trans (mem_closedBall_zero_iff.mp p.2.2))⟩)) := by
        dsimp only [F_out, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hsqu_id _ (by linarith) (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
          hsqv_id _ (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
      have hpb : (p.1, ⟨φ p.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm p.2.1).trans (mem_closedBall_zero_iff.mp p.2.2))⟩) ∈
          puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
        p1bStep3_p181_norm_ge_half_in_puncturedDiscBase G.stage.genus_pos (by dsimp; linarith)
      have hth : F_out (handleToEuc4 p) ∈ G.stage.toThickened.thickening := by
        rw [h1, G.stage.thickening_eq]; exact Or.inl ⟨_, ⟨_, hpb, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp G.stage.toThickened.disjoint_K hth hyK
  let F_disc : CInfFramedDisc b' :=
    { framing := ⟨fun p => F_ext (handleToEuc4 p), hFext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hF_loc_inj
      agrees_boundary := fun q => by
        change F_ext (handleToEuc4 q.1) = b'.map q
        have hq1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp q.2
        have hq2 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ ≤ 1 := by
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2
        dsimp only [F_ext]; split_ifs with hlt; · linarith
        dsimp only [F_out]
        rw [hsqu_id _ (by linarith) (by linarith), hsqv_id _ (by linarith), hb'_eq_base q]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      disjoint_K := hF_disj_K
      extMap := F_ext
      contMDiff_extMap := hFext_cd
      extMap_eq := fun _ => rfl }
  have hF_open_bdy : Disjoint (F_disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b'.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    replace hq : F_ext (handleToEuc4 p) = b'.map q := hq.symm
    dsimp only [F_ext] at hq
    have hp2 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    split_ifs at hq with hlt
    · let p_h : StandardHandle := (p.1, ⟨ρ⁻¹ • φ p.2.1, mem_closedBall_zero_iff.mpr (hρinv_φ_le p.2)⟩)
      have hEq : F_in (handleToEuc4 p) = Δ.disc.framing p_h := by
        dsimp only [F_in, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqv_id _ (by linarith)]
        exact Δ.disc.extMap_eq p_h
      rw [hEq] at hq
      exact Set.disjoint_left.mp Δ.open_disj_bdy ⟨p_h, hp, rfl⟩ ⟨attMap q, hq.symm⟩
    · push Not at hlt
      dsimp only [F_out] at hq
      rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hq hlt
      rw [hsqu_id _ (by linarith) (by linarith), hsqv_id _ (by linarith), hb'_eq_base q] at hq
      let p_s : StandardHandle := (p.1, ⟨φ p.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm p.2.1).trans hp2)⟩)
      let q_s : StandardHandle := (q.1.1, ⟨φ q.1.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm q.1.2.1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩)
      have hps_pb : p_s ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
        p1bStep3_p181_norm_ge_half_in_puncturedDiscBase G.stage.genus_pos (by dsimp [p_s]; linarith)
      have hqs_pb : q_s ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
        p1bStep3_p181_norm_ge_half_in_puncturedDiscBase G.stage.genus_pos
          (by dsimp [q_s]; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
      have hEq_b := G.stage.injOn_base ⟨p_s, hps_pb, rfl⟩ ⟨q_s, hqs_pb, rfl⟩ hq
      have hpq := congrArg (fun x : StandardHandle => ‖(x.1 : Euc2)‖) (isEmbedding_handleToEuc4.injective hEq_b)
      dsimp only [p_s, q_s] at hpq
      rw [mem_sphere_zero_iff_norm.mp q.2] at hpq; linarith
  let F : SmoothCap4D b' := { disc := F_disc, bij_fderiv := hF_bij, open_disj_bdy := hF_open_bdy }
  have hCore_pt : ∀ u : Euc2, ‖u‖ ≤ 1 → F_ext (euc2ProdToEuc4 (u, 0)) = Δ.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
    intro u hu
    dsimp only [F_ext]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    split_ifs with hlt
    · dsimp only [F_in]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqv_id 0 (by rw [norm_zero]; linarith), hφ_zero, smul_zero]
    · push Not at hlt
      dsimp only [F_out]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsqu_id u (by linarith) (by linarith),
        hsqv_id 0 (by rw [norm_zero]; linarith), hφ_zero]
      let p0 : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h1 := hΔ_col p0 (by dsimp [p0]; linarith)
      rw [← Δ.disc.extMap_eq p0] at h1
      change Δ.disc.extMap (euc2ProdToEuc4 (u, 0)) = _ at h1
      rw [h1]
      change G.stage.baseMap (euc2ProdToEuc4 (u, 0)) = G.stage.baseMap (baseStripMap4D 0 ρ (euc2ProdToEuc4 (u, 0)))
      congr 1; unfold baseStripMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [normalStripBlendMap_eq_affine (by linarith)]
      apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
      ext i; fin_cases i <;> simp [Real.sin_zero]
  refine ⟨b', F, fun u => by
    rw [← discCoreMap4D_eq_core F.disc u, ← discCoreMap4D_eq_core Δ.disc u]
    exact hCore_pt u.1 (mem_closedBall_zero_iff.mp u.2), fun u hu => hCore_pt u hu.le, ?_⟩
  -- Exact collar germ on `𝓝ˢ attachingCircle`:
  let v_lim : ℝ := min a_φ (1 + ε_s / 2)
  have hvlim0 : 0 < v_lim := lt_min haφ0 (by linarith)
  let U_ac : Set complexTwoSpace :=
    {w : complexTwoSpace | r_a' < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ ∧
      ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ < 1 + ε_s / 2 ∧
      ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ < v_lim}
  have hUac_o : IsOpen U_ac := by
    have hc1 : Continuous (fun w : complexTwoSpace => ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖) :=
      continuous_norm.comp (continuous_fst.comp (contDiff_euc4ToEuc2Prod.continuous.comp complexTwoToEuc4CLE_A8.continuous))
    have hc2 : Continuous (fun w : complexTwoSpace => ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖) :=
      continuous_norm.comp (continuous_snd.comp (contDiff_euc4ToEuc2Prod.continuous.comp complexTwoToEuc4CLE_A8.continuous))
    exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const))
  have hUac_sub : attachingCircle ⊆ U_ac := by
    intro w hw
    rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
    have hn1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ = 1 := by
      have : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1 = complexToEuc2CLE_A8 w.1 := rfl
      rw [this, complexToEuc2CLE_A8_norm, hw1]
    have hn2 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ = 0 := by
      have : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2 = complexToEuc2CLE_A8 w.2 := rfl
      rw [this, hw2, map_zero, norm_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  filter_upwards [hUac_o.mem_nhdsSet.mpr hUac_sub] with w ⟨h1, h2, h3⟩
  change F_ext (complexTwoToEuc4CLE_A8 w) = G.stage.baseMap (complexTwoToEuc4CLE_A8 w)
  dsimp only [F_ext]; split_ifs with hlt; · linarith
  dsimp only [F_out]
  rw [hsqu_id _ (by linarith) h2.le, hsqv_id _ (h3.le.trans (min_le_right _ _)),
    hφ_id _ (lt_of_lt_of_le h3 (min_le_left _ _)), euc2ProdToEuc4_euc4ToEuc2Prod]

end CollarRestore

/-! ## Section 2 — Multi-Slot Height `3 → 2` Split, Push `C₈⁺`, & Balanced `F₇⁺` Contraction -/

section MultiSlotSplitAndFPlus

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p181_openCapsCarrier_sub_capsCarrier {K : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K} (H : SmoothModelGrope4D b d),
      SmoothModelGrope4D.openCapsCarrier H ⊆ SmoothModelGrope4D.capsCarrier H
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, H => union_subset_union
      (iUnion_mono fun j => p181_openCapsCarrier_sub_capsCarrier (H.childA j))
      (iUnion_mono fun j => p181_openCapsCarrier_sub_capsCarrier (H.childB j))

private lemma p181_subCap_open_and_inj {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    (C.subCap hα hρ0 hρ32).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
    Function.Injective (C.subCap hα hρ0 hρ32).disc.framing := by
  have hmk : ∀ p : StandardHandle, ∃ v : ClosedD2,
      (C.subCap hα hρ0 hρ32).disc.framing p = C.disc.framing (p.1, v) ∧
      v.1 0 = ρ * p.2.1 0 ∧ v.1 1 = Real.sin α + ρ * p.2.1 1 := fun p => by
    have hsin : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
    have hmem : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hsp : (WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1] : Euc2) =
          WithLp.toLp 2 ![0, Real.sin α] + ρ • p.2.1 := by ext i; fin_cases i <;> simp
      rw [hsp]
      calc ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2) + ρ • p.2.1‖
          ≤ ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ + ‖ρ • p.2.1‖ := norm_add_le _ _
        _ = |Real.sin α| + ρ * ‖p.2.1‖ := by
            have hn : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ = |Real.sin α| := by
              have hsq : ‖(WithLp.toLp 2 ![0, Real.sin α] : Euc2)‖ ^ 2 = |Real.sin α| ^ 2 := by
                rw [euc2_norm_sq_expand, sq_abs]; simp
              nlinarith [norm_nonneg (WithLp.toLp 2 ![0, Real.sin α] : Euc2), abs_nonneg (Real.sin α)]
            rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    refine ⟨⟨_, hmem⟩, ?_, by simp, by simp⟩
    rw [← (C.subCap hα hρ0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, ⟨_, hmem⟩)]
    rfl
  constructor
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨v, hv, _, _⟩ := hmk p; exact ⟨(p.1, v), hp, hv.symm⟩
  · intro p₁ p₂ hEq
    obtain ⟨v₁, hv₁, h10, h11⟩ := hmk p₁; obtain ⟨v₂, hv₂, h20, h21⟩ := hmk p₂
    rw [hv₁, hv₂] at hEq
    have hpair := hInj hEq
    have hu : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
    have hv : v₁ = v₂ := (Prod.mk.inj hpair).2
    have h0 : p₁.2.1 0 = p₂.2.1 0 :=
      mul_left_cancel₀ hρ0.ne' (h10.symm.trans ((congrArg (fun w : ClosedD2 => w.1 0) hv).trans h20))
    have h1 : p₁.2.1 1 = p₂.2.1 1 :=
      mul_left_cancel₀ hρ0.ne' (by linarith [h11, h21, congrArg (fun w : ClosedD2 => w.1 1) hv])
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))

set_option maxHeartbeats 4800000 in
/-- **Multi-Slot Height `3 → 2` Split + `C₈⁺` Push-Off + Balanced `F₇⁺` Contraction**:
Given a height-3 grope + embedded meridian `(T_ext, D_ext)` and a finite pairwise-disjoint family
of height-2 `(+)`-side gropes `G_out : ∀ t : ι, SmoothModelGrope4D (b_out t) 2` inside `Ω_dual \ Z_bad`,
plus any slot count `M_slots : ℕ`:
1. Shrinks each `G_out t → G_keep t` off `T_ext.carrier ∪ range D_ext.framing`.
2. Simultaneously splits `T_ext` into `M_slots` **strictly pairwise-disjoint height-2 capped gropes**
   `(T_ext2 q, D_ext2 q)` (`q : Fin M_slots`, `D_ext2 q = D_ext.subCap (α_h q) ρ_h`) while pushing
   ALL Stage-8 leaf caps of ALL `G_keep t` completely off `⋃ q, (T_ext2 q).carrier`!
3. Contracts the pushed `G_push` (`2 → 1 → 0_bal`) and restores exact outer collar germs
   (`p1bStep3_p181_restore_subDisc0_collar_germ`), producing globally pairwise core-disjoint,
   balanced, self-transverse, finite-DP, triple-free caps `F_cap t` completely disjoint from
   `⋃ q, ((T_ext2 q).carrier ∪ range (D_ext2 q).framing)`! -/
theorem p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {Ω_dual Z_bad : Set M}
    (hΩ_open : IsOpen Ω_dual) (hΩ_obs : Disjoint Ω_dual K_obs)
    (hZbad_cl : IsClosed Z_bad)
    {b_ext : FramedDiskBoundary M K_obs}
    (T_ext : SmoothModelGrope4D b_ext 3) (D_ext : SmoothCap4D b_ext)
    (hDext_inj : Function.Injective D_ext.disc.framing)
    (hText_UZ : T_ext.carrier ⊆ Ω_dual \ Z_bad)
    (hDext_open_disj_Text : Disjoint (D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_ext.carrier)
    (hText_openCaps_disj_Dext : Disjoint T_ext.openCapsCarrier (Set.range D_ext.disc.framing))
    (_hDext_sub_Ω : Set.range D_ext.disc.framing ⊆ Ω_dual)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {b_out : ι → FramedDiskBoundary M K_obs}
    (G_out : ∀ t : ι, SmoothModelGrope4D (b_out t) 2)
    (hGout_pw : Pairwise fun t₁ t₂ : ι => Disjoint (G_out t₁).carrier (G_out t₂).carrier)
    (hGout_leaf_tr : ∀ (t : ι) (i : GropeLeafCapIndex (G_out t)) (x y : ClosedD2), x ≠ y →
      (gropeLeafCap (G_out t) i).disc.core x = (gropeLeafCap (G_out t) i).disc.core y →
      IsManifoldTransverseAt 4
        (discCoreMap4D (gropeLeafCap (G_out t) i).disc)
        (discCoreMap4D (gropeLeafCap (G_out t) i).disc) x.1 y.1)
    (hGout_car_sub : ∀ t : ι, (G_out t).carrier \ Set.range (b_out t).map ⊆ Ω_dual \ Z_bad)
    (hGout_horiz_disj : ∀ t : ι,
      Disjoint (p1bStep3_p181_grope2_horizSlice (G_out t)) (T_ext.carrier ∪ Set.range D_ext.disc.framing))
    (hGout_caps_disj_bodyD : ∀ t : ι,
      Disjoint (G_out t).capsCarrier (T_ext.bodyCarrier ∪ Set.range D_ext.disc.framing))
    (M_slots : ℕ) :
    ∃ (α_h : Fin M_slots → ℝ) (ρ_h : ℝ)
      (hα_h : ∀ q : Fin M_slots, |α_h q| ≤ 1 / 16) (hρ_h0 : 0 < ρ_h) (hρ_h32 : ρ_h ≤ 1 / 32)
      (T_ext2 : ∀ q : Fin M_slots, SmoothModelGrope4D (b_ext.subDisc (hα_h q) hρ_h0 hρ_h32) 2)
      (D_ext2 : ∀ q : Fin M_slots, SmoothCap4D (b_ext.subDisc (hα_h q) hρ_h0 hρ_h32))
      (b_F : ι → FramedDiskBoundary M K_obs)
      (F_cap : ∀ t : ι, SmoothCap4D (b_F t)),
      (∀ q, (T_ext2 q).carrier ⊆ Ω_dual \ Z_bad) ∧
      (∀ q, (T_ext2 q).bodyCarrier ⊆ T_ext.bodyCarrier) ∧
      (∀ q, Set.range (D_ext2 q).disc.framing ⊆ Set.range D_ext.disc.framing) ∧
      (∀ q, Function.Injective (D_ext2 q).disc.framing) ∧
      (∀ q (p : StandardHandle), (D_ext2 q).disc.framing p = (D_ext.subCap (hα_h q) hρ_h0 hρ_h32).disc.framing p) ∧
      Function.Injective α_h ∧
      (∀ q, Disjoint ((D_ext2 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (T_ext2 q).carrier) ∧
      (∀ q, Disjoint (T_ext2 q).openCapsCarrier (Set.range (D_ext2 q).disc.framing)) ∧
      Pairwise (fun q₁ q₂ : Fin M_slots =>
        Disjoint ((T_ext2 q₁).carrier ∪ Set.range (D_ext2 q₁).disc.framing)
          ((T_ext2 q₂).carrier ∪ Set.range (D_ext2 q₂).disc.framing)) ∧
      (∀ t, (F_cap t).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ Ω_dual \ Z_bad) ∧
      (∀ t, Set.range (F_cap t).disc.core ⊆ (Ω_dual \ Z_bad) ∪ Set.range (b_out t).map) ∧
      (∀ t q, Disjoint (Set.range (F_cap t).disc.core) ((T_ext2 q).carrier ∪ Set.range (D_ext2 q).disc.framing)) ∧
      (∀ t, ((F_cap t).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((G_out t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Pairwise (fun t₁ t₂ : ι => Disjoint (Set.range (F_cap t₁).disc.core) (Set.range (F_cap t₂).disc.core)) ∧
      (∀ t (u v : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → u ≠ v →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ t (u v : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → u ≠ v →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D (F_cap t).disc) (discCoreMap4D (F_cap t).disc) u v) ∧
      (∀ t, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F_cap t).disc.core p.1 = (F_cap t).disc.core p.2}.Finite) ∧
      (∀ t (u v w : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → w ∈ ClosedD2 →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v →
        discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc w → u = v ∨ u = w ∨ v = w) ∧
      (∀ t, discSelfInterSignSum orient (F_cap t).disc = 0) := by
  classical
  have hText_cl : IsClosed (T_ext.carrier ∪ Set.range D_ext.disc.framing) :=
    ((SmoothModelGrope4D.isCompact_bodyCarrier T_ext).union
      (SmoothModelGrope4D.isCompact_capsCarrier T_ext)).isClosed.union
      (isCompact_range D_ext.disc.framing.continuous).isClosed
  -- Step 1: Shrink each `G_out t` to `G_keep t` off `T_ext.carrier ∪ range D_ext.framing`!
  have hα0_2 : |(0 : ℝ)| ≤ gropeShiftBound 2 := by simp [gropeShiftBound]
  have hα0_16 : |(0 : ℝ)| ≤ 1 / 16 := by norm_num
  have hρkeep_ex : ∀ t : ι, ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32),
      Disjoint ((G_out t).subGrope hα0_2 hρ0 hρ32).1.bodyCarrier
        (T_ext.carrier ∪ Set.range D_ext.disc.framing) := fun t => by
    obtain ⟨ρ, hρ0, hρ32, hsub⟩ :=
      p1bStep3_p181_grope2_subGrope_zero_subset_open (G_out t) hText_cl.isOpen_compl
        (Set.disjoint_left.mp (hGout_horiz_disj t))
    exact ⟨ρ, hρ0, hρ32, Set.disjoint_left.mpr fun _ hy hT => hsub hρ0 le_rfl hρ32 hα0_2 hy hT⟩
  choose ρ_k hρk0 hρk32 hGkeep_disj_TextD using hρkeep_ex
  let b_keep (t : ι) : FramedDiskBoundary M K_obs := (b_out t).subDisc hα0_16 (hρk0 t) (hρk32 t)
  let G_keep (t : ι) : SmoothModelGrope4D (b_keep t) 2 := ((G_out t).subGrope hα0_2 (hρk0 t) (hρk32 t)).1
  have hGkeep_body_sub : ∀ t, (G_keep t).bodyCarrier ⊆ (G_out t).bodyCarrier := fun t =>
    ((G_out t).subGrope hα0_2 (hρk0 t) (hρk32 t)).2.1
  have hGkeep_caps_sub : ∀ t, (G_keep t).capsCarrier ⊆ (G_out t).capsCarrier := fun t =>
    ((G_out t).subGrope hα0_2 (hρk0 t) (hρk32 t)).2.2.1
  have hGkeep_open_sub : ∀ t, (G_keep t).openCapsCarrier ⊆ (G_out t).openCapsCarrier := fun t =>
    ((G_out t).subGrope hα0_2 (hρk0 t) (hρk32 t)).2.2.2.1
  let K_Gkeep_bodies : Set M := ⋃ t : ι, (G_keep t).bodyCarrier
  have hKGk_cl : IsClosed K_Gkeep_bodies :=
    (isCompact_iUnion fun t => SmoothModelGrope4D.isCompact_bodyCarrier (G_keep t)).isClosed
  -- Step 2: Build `M_slots` parallel shifted copies `T_copy q` & `M_raw q` of `(T_ext, D_ext)`!
  let B : ℝ := gropeShiftBound 3
  have hB_pos : 0 < B := by dsimp [B, gropeShiftBound]; positivity
  let step : ℝ := B / ((M_slots : ℝ) + 1)
  have hstep_pos : 0 < step := div_pos hB_pos (by positivity)
  let α_h : Fin M_slots → ℝ := fun q => ((q.1 : ℝ) + 1) * step - B / 2
  have hα_gb : ∀ q : Fin M_slots, |α_h q| ≤ B := fun q => by
    dsimp only [α_h, step]
    have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg q.1
    have hqM : ((q.1 : ℝ) + 1) ≤ (M_slots : ℝ) + 1 := by
      have : (q.1 : ℝ) < (M_slots : ℝ) := Nat.cast_lt.mpr q.2; linarith
    have hmul_le : ((q.1 : ℝ) + 1) * (B / ((M_slots : ℝ) + 1)) ≤ B := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hmul_pos : 0 ≤ ((q.1 : ℝ) + 1) * (B / ((M_slots : ℝ) + 1)) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hα_h : ∀ q : Fin M_slots, |α_h q| ≤ 1 / 16 := fun q =>
    ((hα_gb q).trans (gropeShiftBound_le_200 3)).trans (by norm_num)
  let ρ_h : ℝ := min (step / 6) (1 / 32)
  have hρ_h0 : 0 < ρ_h := lt_min (by positivity) (by norm_num)
  have hρ_h32 : ρ_h ≤ 1 / 32 := min_le_right _ _
  have hsep : ∀ {q₁ q₂ : Fin M_slots}, q₁ ≠ q₂ → 5 * ρ_h ≤ |α_h q₁ - α_h q₂| := fun {q₁ q₂} hne => by
    have hneN : q₁.1 ≠ q₂.1 := fun h => hne (Fin.ext h)
    have hdiff : α_h q₁ - α_h q₂ = ((q₁.1 : ℝ) - (q₂.1 : ℝ)) * step := by dsimp only [α_h]; ring
    rw [hdiff, abs_mul, abs_of_pos hstep_pos]
    have hge1 : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hneN with hlt | hgt
      · have : (q₁.1 : ℝ) + 1 ≤ (q₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (q₂.1 : ℝ) + 1 ≤ (q₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hρ_le : ρ_h ≤ step / 6 := min_le_left _ _
    nlinarith only [hge1, hρ_le, hstep_pos]
  let b_q (q : Fin M_slots) : FramedDiskBoundary M K_obs := b_ext.subDisc (hα_h q) hρ_h0 hρ_h32
  let T_copy (q : Fin M_slots) : SmoothModelGrope4D (b_q q) 3 :=
    (SmoothModelGrope4D.subGrope T_ext (hα_gb q) hρ_h0 hρ_h32).1
  have hTc_body : ∀ q, (T_copy q).bodyCarrier ⊆ T_ext.bodyCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_ext (hα_gb q) hρ_h0 hρ_h32).2.1
  have hTc_open : ∀ q, (T_copy q).openCapsCarrier ⊆ T_ext.openCapsCarrier := fun q =>
    (SmoothModelGrope4D.subGrope T_ext (hα_gb q) hρ_h0 hρ_h32).2.2.2.1
  have hTc_pw : Pairwise fun q₁ q₂ : Fin M_slots => Disjoint (T_copy q₁).bodyCarrier (T_copy q₂).bodyCarrier :=
    fun q₁ q₂ hne => SmoothModelGrope4D.subGrope_body_disjoint T_ext (hα_gb q₁) (hα_gb q₂) hρ_h0 hρ_h32 (hsep hne)
  let D_ext2 (q : Fin M_slots) : SmoothCap4D (b_q q) := D_ext.subCap (hα_h q) hρ_h0 hρ_h32
  have hD2_rng : ∀ q, Set.range (D_ext2 q).disc.framing ⊆ Set.range D_ext.disc.framing :=
    fun q => D_ext.subCap_range_subset (hα_h q) hρ_h0 hρ_h32
  have hD2_open : ∀ q, (D_ext2 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun q => (p181_subCap_open_and_inj D_ext hDext_inj (hα_h q) hρ_h0 hρ_h32).1
  have hD2_inj : ∀ q, Function.Injective (D_ext2 q).disc.framing :=
    fun q => (p181_subCap_open_and_inj D_ext hDext_inj (hα_h q) hρ_h0 hρ_h32).2
  have hD2_pw : Pairwise fun q₁ q₂ : Fin M_slots =>
      Disjoint (Set.range (D_ext2 q₁).disc.framing) (Set.range (D_ext2 q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqH := hDext_inj hEq.symm
    have hy : Real.sin (α_h q₁) + ρ_h * (p₁.2 : Euc2) 1 = Real.sin (α_h q₂) + ρ_h * (p₂.2 : Euc2) 1 := by
      have := congrArg (fun p : StandardHandle => (p.2 : Euc2) 1) hEqH
      simpa [Matrix.cons_val_one] using this
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α_h q₁) + ρ_h * (p₁.2 : Euc2) 1) - Real.sin (α_h q₁)| ≤ 2 * ρ_h := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_h0]; nlinarith only [hw1, hρ_h0]
    have h2 : |(Real.sin (α_h q₂) + ρ_h * (p₂.2 : Euc2) 1) - Real.sin (α_h q₂)| ≤ 2 * ρ_h := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_h0]; nlinarith only [hw2, hρ_h0]
    exact sin_band_disjoint (hα_h q₁) (hα_h q₂) hρ_h0 (hsep hne) h1 (hy ▸ h2)
  -- Step 3: Index all Stage-3 height-1 sub-gropes of `T_copy` AND all Stage-8 leaf caps of `G_keep`!
  let Idx1 (q : Fin M_slots) := Fin (T_copy q).stage.toThickened.genus ⊕ Fin (T_copy q).stage.toThickened.genus
  let b1 (q : Fin M_slots) (x : Idx1 q) : FramedDiskBoundary M K_obs :=
    Sum.elim (T_copy q).stage.toThickened.basisA (T_copy q).stage.toThickened.basisB x
  let G1_copy (q : Fin M_slots) (x : Idx1 q) : SmoothModelGrope4D (b1 q x) 2 :=
    match x with | Sum.inl j => (T_copy q).childA j | Sum.inr j => (T_copy q).childB j
  let Idx3 := Σ (q : Fin M_slots) (x : Idx1 q),
    Fin (G1_copy q x).stage.toThickened.genus ⊕ Fin (G1_copy q x).stage.toThickened.genus
  let e3 : Fin (Fintype.card Idx3) ≃ Idx3 := (Fintype.equivFin Idx3).symm
  let b3 (p : Idx3) : FramedDiskBoundary M K_obs :=
    Sum.elim (G1_copy p.1 p.2.1).stage.toThickened.basisA (G1_copy p.1 p.2.1).stage.toThickened.basisB p.2.2
  let G3 (p : Idx3) : SmoothModelGrope4D (b3 p) 1 :=
    match p with
    | ⟨q, x, Sum.inl l⟩ => (G1_copy q x).childA l
    | ⟨q, x, Sum.inr l⟩ => (G1_copy q x).childB l
  have hG1_body_sub : ∀ q x, SmoothModelGrope4D.bodyCarrier (G1_copy q x) ⊆ (T_copy q).bodyCarrier := by
    intro q x; cases x with
    | inl j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    | inr j =>
      exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB l)) j).trans
        subset_union_right
  have hS3_sub_G1body : ∀ p : Idx3,
      (G3 p).stage.toThickened.thickening ⊆ SmoothModelGrope4D.bodyCarrier (G1_copy p.1 p.2.1) := by
    rintro ⟨q, x, l | l⟩
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1_copy q x).childA r)) l).trans
          (subset_union_right.trans subset_union_left))
    · exact (subset_union_left.trans subset_union_left).trans
        ((subset_iUnion (fun r => SmoothModelGrope4D.bodyCarrier ((G1_copy q x).childB r)) l).trans
          subset_union_right)
  have hS3_sub_Tcbody : ∀ p : Idx3, (G3 p).stage.toThickened.thickening ⊆ (T_copy p.1).bodyCarrier :=
    fun p => (hS3_sub_G1body p).trans (hG1_body_sub p.1 p.2.1)
  have hS3_pw : Pairwise fun p₁ p₂ : Idx3 =>
      Disjoint (G3 p₁).stage.toThickened.thickening (G3 p₂).stage.toThickened.thickening := by
    rintro ⟨q₁, x₁, y₁⟩ ⟨q₂, x₂, y₂⟩ hne
    by_cases hq : q₁ = q₂
    · subst hq
      by_cases hx : x₁ = x₂
      · subst hx
        have hy : y₁ ≠ y₂ := fun h => hne (by subst h; rfl)
        have h1 : (G3 ⟨q₁, x₁, y₁⟩).stage.toThickened.thickening ⊆
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childB l)) y₁ := by
          cases y₁ <;> exact subset_union_left.trans subset_union_left
        have h2 : (G3 ⟨q₁, x₁, y₂⟩).stage.toThickened.thickening ⊆
            Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childA l))
              (fun l => SmoothModelGrope4D.bodyCarrier ((G1_copy q₁ x₁).childB l)) y₂ := by
          cases y₂ <;> exact subset_union_left.trans subset_union_left
        exact ((G1_copy q₁ x₁).child_body_pw hy).mono h1 h2
      · have h1 : SmoothModelGrope4D.bodyCarrier (G1_copy q₁ x₁) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB j)) x₁ := by
          cases x₁ <;> rfl
        have h2 : SmoothModelGrope4D.bodyCarrier (G1_copy q₁ x₂) =
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier ((T_copy q₁).childB j)) x₂ := by
          cases x₂ <;> rfl
        exact ((T_copy q₁).child_body_pw hx).mono
          (h1 ▸ hS3_sub_G1body ⟨q₁, x₁, y₁⟩) (h2 ▸ hS3_sub_G1body ⟨q₁, x₂, y₂⟩)
    · exact (hTc_pw hq).mono (hS3_sub_Tcbody _) (hS3_sub_Tcbody _)
  have hC3_sub_Topen : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ T_ext.openCapsCarrier := by
    rintro ⟨q, x, l | l⟩ s r
    · refine Subset.trans ?_ (hTc_open q)
      have hsub1 : (if s then (((G1_copy q x).childA l).childB r).disc.framing
            else (((G1_copy q x).childA l).childA r).disc.framing) ''
          {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ SmoothModelGrope4D.openCapsCarrier (G1_copy q x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childA l).childA k).disc.framing '' _) r).trans
              subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childA k)) l).trans
              subset_union_left)
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childA l).childB k).disc.framing '' _) r).trans
              subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childA k)) l).trans
              subset_union_left)
      cases x with
      | inl j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) j).trans subset_union_left)
      | inr j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) j).trans subset_union_right)
    · refine Subset.trans ?_ (hTc_open q)
      have hsub1 : (if s then (((G1_copy q x).childB l).childB r).disc.framing
            else (((G1_copy q x).childB l).childA r).disc.framing) ''
          {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ SmoothModelGrope4D.openCapsCarrier (G1_copy q x) := by
        cases s
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childB l).childA k).disc.framing '' _) r).trans
              subset_union_left).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childB k)) l).trans
              subset_union_right)
        · exact ((subset_iUnion (fun k => (((G1_copy q x).childB l).childB k).disc.framing '' _) r).trans
              subset_union_right).trans
            ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((G1_copy q x).childB k)) l).trans
              subset_union_right)
      cases x with
      | inl j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childA k)) j).trans subset_union_left)
      | inr j => exact hsub1.trans ((subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier ((T_copy q).childB k)) j).trans subset_union_right)
  have hTopen_disj_Tbody : Disjoint T_ext.openCapsCarrier T_ext.bodyCarrier :=
    Disjoint.union_left (disjoint_iUnion_left.mpr fun j => T_ext.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => T_ext.child_openCaps_disj_body (Sum.inr j))
  have hTopen_sub_caps : T_ext.openCapsCarrier ⊆ T_ext.capsCarrier :=
    p181_openCapsCarrier_sub_capsCarrier T_ext
  let Z12_q (q : Fin M_slots) : Set M :=
    (T_copy q).stage.toThickened.thickening ∪
      (⋃ j : Fin (T_copy q).stage.toThickened.genus, ((T_copy q).childA j).stage.toThickened.thickening) ∪
      (⋃ j : Fin (T_copy q).stage.toThickened.genus, ((T_copy q).childB j).stage.toThickened.thickening)
  have hZ12q_cpt : ∀ q, IsCompact (Z12_q q) := fun q =>
    ((T_copy q).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => ((T_copy q).childA j).stage.toThickened.isCompact_thickening)).union
      (isCompact_iUnion fun j => ((T_copy q).childB j).stage.toThickened.isCompact_thickening)
  have hZ12q_sub_Tc : ∀ q, Z12_q q ⊆ (T_copy q).bodyCarrier := fun q =>
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => subset_union_left.trans subset_union_left).trans subset_union_right)
  have hS3_inter_Z12q : ∀ p : Idx3,
      (G3 p).stage.toThickened.thickening ∩ Z12_q p.1 ⊆ Set.range (b3 p).map := by
    rintro ⟨q, x, y⟩ z ⟨hz3, hz12⟩
    have hnotSt1 : z ∉ (T_copy q).stage.toThickened.thickening := by
      intro hzSt1
      have hmem : z ∈ SmoothModelGrope4D.bodyCarrier (G1_copy q x) ∩ (T_copy q).stage.toThickened.thickening :=
        ⟨hS3_sub_G1body ⟨q, x, y⟩ hz3, hzSt1⟩
      have hb1 : z ∈ Set.range (b1 q x).map := by
        cases x with
        | inl j => exact ((T_copy q).childA_inter_stage j).subset hmem
        | inr j => exact ((T_copy q).childB_inter_stage j).subset hmem
      have htor : z ∈ (G1_copy q x).stage.torusMap (Sum.elim id id y) '' modelPuncturedTorus4D := by
        have hmem2 : z ∈ SmoothModelGrope4D.bodyCarrier (G3 ⟨q, x, y⟩) ∩ (G1_copy q x).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hz3, (G1_copy q x).stage.toThickened.bdry_subset hb1⟩
        have hb3 : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by
          cases y with
          | inl l => exact ((G1_copy q x).childA_inter_stage l).subset hmem2
          | inr l => exact ((G1_copy q x).childB_inter_stage l).subset hmem2
        cases y with
        | inl l => exact ((G1_copy q x).stage.basisA_subset_bdry l hb3).1
        | inr l => exact ((G1_copy q x).stage.basisB_subset_bdry l hb3).1
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G1_copy q x).stage (Sum.elim id id y)) htor hb1
    rcases hz12 with (hSt1 | hA) | hB
    · exact (hnotSt1 hSt1).elim
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      have hxj : x = Sum.inl j := by
        by_contra hne
        have hdisj := (T_copy q).child_body_pw hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) x := by
          cases x with
          | inl r => exact hS3_sub_G1body ⟨q, Sum.inl r, y⟩ hz3
          | inr r => exact hS3_sub_G1body ⟨q, Sum.inr r, y⟩ hz3
        exact Set.disjoint_left.mp hdisj h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inr r => exact absurd hxj (by simp)
      | inl r =>
        obtain rfl : r = j := Sum.inl.inj hxj
        have hmem2 : z ∈ SmoothModelGrope4D.bodyCarrier (G3 ⟨q, Sum.inl r, y⟩) ∩ (G1_copy q (Sum.inl r)).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hz3, hj⟩
        cases y with
        | inl l => exact ((G1_copy q (Sum.inl r)).childA_inter_stage l).subset hmem2
        | inr l => exact ((G1_copy q (Sum.inl r)).childB_inter_stage l).subset hmem2
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      have hxj : x = Sum.inr j := by
        by_contra hne
        have hdisj := (T_copy q).child_body_pw hne
        have h1 : z ∈ Sum.elim (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childA r))
            (fun r => SmoothModelGrope4D.bodyCarrier ((T_copy q).childB r)) x := by
          cases x with
          | inl r => exact hS3_sub_G1body ⟨q, Sum.inl r, y⟩ hz3
          | inr r => exact hS3_sub_G1body ⟨q, Sum.inr r, y⟩ hz3
        exact Set.disjoint_left.mp hdisj h1 ((subset_union_left.trans subset_union_left) hj)
      cases x with
      | inl r => exact absurd hxj (by simp)
      | inr r =>
        obtain rfl : r = j := Sum.inr.inj hxj
        have hmem2 : z ∈ SmoothModelGrope4D.bodyCarrier (G3 ⟨q, Sum.inr r, y⟩) ∩ (G1_copy q (Sum.inr r)).stage.toThickened.thickening :=
          ⟨(subset_union_left.trans subset_union_left) hz3, hj⟩
        cases y with
        | inl l => exact ((G1_copy q (Sum.inr r)).childA_inter_stage l).subset hmem2
        | inr l => exact ((G1_copy q (Sum.inr r)).childB_inter_stage l).subset hmem2
  -- Closed avoided set `Z_all` for sequential Stage-3 contraction + leaf push-off:
  let Z_all : Set M :=
    Z_bad ∪ K_Gkeep_bodies ∪ (⋃ q : Fin M_slots, Z12_q q) ∪ Set.range D_ext.disc.framing
  have hZall_cl : IsClosed Z_all :=
    ((hZbad_cl.union hKGk_cl).union (isCompact_iUnion hZ12q_cpt).isClosed).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed
  have hS3_UZ : ∀ p : Idx3, (G3 p).stage.toThickened.thickening \ Set.range (b3 p).map ⊆ Ω_dual \ Z_all := by
    rintro ⟨q, x, y⟩ z ⟨hz3, hznb⟩
    have hzT : z ∈ T_ext.bodyCarrier := hTc_body q (hS3_sub_Tcbody ⟨q, x, y⟩ hz3)
    refine ⟨(hText_UZ (Or.inl hzT)).1, ?_⟩
    rintro (((hZ | hGk) | hZ12) | hD)
    · exact (hText_UZ (Or.inl hzT)).2 hZ
    · rcases mem_iUnion.mp hGk with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hGkeep_disj_TextD t) ht (Or.inl (Or.inl hzT))
    · rcases mem_iUnion.mp hZ12 with ⟨q', hq'⟩
      by_cases hqq' : q = q'
      · subst hqq'; exact hznb (hS3_inter_Z12q ⟨q, x, y⟩ ⟨hz3, hq'⟩)
      · exact Set.disjoint_left.mp (hTc_pw hqq') (hS3_sub_Tcbody ⟨q, x, y⟩ hz3) (hZ12q_sub_Tc q' hq')
    · rcases hD with ⟨u, huEq⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hDext_open_disj_Text ⟨u, hu, huEq⟩ (Or.inl hzT)
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        have hb_ext : z ∈ Set.range b_ext.map := ⟨qu, (D_ext.disc.agrees_boundary qu).symm.trans huEq⟩
        have hmem_Tc : z ∈ (T_copy q).bodyCarrier ∩ Set.range b_ext.map := ⟨hS3_sub_Tcbody ⟨q, x, y⟩ hz3, hb_ext⟩
        rw [(SmoothModelGrope4D.subGrope T_ext (hα_gb q) hρ_h0 hρ_h32).2.2.2.2] at hmem_Tc
        have hSt1' : z ∈ Z12_q q := Or.inl (Or.inl ((T_copy q).stage.toThickened.bdry_subset hmem_Tc))
        exact hznb (hS3_inter_Z12q ⟨q, x, y⟩ ⟨hz3, hSt1'⟩)
  have hC3_UZ : ∀ (p : Idx3) (s : Bool) (r : Fin (G3 p).stage.toThickened.genus),
      (if s then ((G3 p).childB r).disc.framing else ((G3 p).childA r).disc.framing) ''
        {u : StandardHandle | (u.1 : Euc2) ∈ OpenD2} ⊆ Ω_dual \ Z_all := by
    intro p s r z hz
    have hzO := hC3_sub_Topen p s r hz
    refine ⟨(hText_UZ (Or.inr (hTopen_sub_caps hzO))).1, ?_⟩
    rintro (((hZ | hGk) | hZ12) | hD)
    · exact (hText_UZ (Or.inr (hTopen_sub_caps hzO))).2 hZ
    · rcases mem_iUnion.mp hGk with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hGkeep_disj_TextD t) ht (Or.inl (Or.inr (hTopen_sub_caps hzO)))
    · rcases mem_iUnion.mp hZ12 with ⟨q', hq'⟩
      exact Set.disjoint_left.mp hTopen_disj_Tbody hzO (hTc_body q' (hZ12q_sub_Tc q' hq'))
    · exact Set.disjoint_left.mp hText_openCaps_disj_Dext hzO hD
  -- Index all Stage-8 leaf caps across all `t : ι`:
  let LeafIdx := Σ t : ι, Σ j : Fin (G_keep t).stage.toThickened.genus,
    (Fin ((G_keep t).childA j).stage.toThickened.genus ⊕ Fin ((G_keep t).childA j).stage.toThickened.genus) ⊕
    (Fin ((G_keep t).childB j).stage.toThickened.genus ⊕ Fin ((G_keep t).childB j).stage.toThickened.genus)
  let eLeaf : Fin (Fintype.card LeafIdx) ≃ LeafIdx := (Fintype.equivFin LeafIdx).symm
  let bLeaf (idx : LeafIdx) : FramedDiskBoundary M K_obs :=
    match idx with
    | ⟨t, j, Sum.inl (Sum.inl l)⟩ => ((G_keep t).childA j).stage.toThickened.basisA l
    | ⟨t, j, Sum.inl (Sum.inr l)⟩ => ((G_keep t).childA j).stage.toThickened.basisB l
    | ⟨t, j, Sum.inr (Sum.inl l)⟩ => ((G_keep t).childB j).stage.toThickened.basisA l
    | ⟨t, j, Sum.inr (Sum.inr l)⟩ => ((G_keep t).childB j).stage.toThickened.basisB l
  let capLeaf (idx : LeafIdx) : SmoothCap4D (bLeaf idx) :=
    match idx with
    | ⟨t, j, Sum.inl (Sum.inl l)⟩ => ((G_keep t).childA j).childA l
    | ⟨t, j, Sum.inl (Sum.inr l)⟩ => ((G_keep t).childA j).childB l
    | ⟨t, j, Sum.inr (Sum.inl l)⟩ => ((G_keep t).childB j).childA l
    | ⟨t, j, Sum.inr (Sum.inr l)⟩ => ((G_keep t).childB j).childB l
  have hCapLeaf_in_caps : ∀ idx : LeafIdx, Set.range (capLeaf idx).disc.framing ⊆ (G_out idx.1).capsCarrier := by
    rintro ⟨t, j, (l | l) | (l | l)⟩
    · exact ((subset_iUnion _ l).trans subset_union_left).trans
        (((subset_iUnion _ j).trans subset_union_left).trans (hGkeep_caps_sub t))
    · exact ((subset_iUnion _ l).trans subset_union_right).trans
        (((subset_iUnion _ j).trans subset_union_left).trans (hGkeep_caps_sub t))
    · exact ((subset_iUnion _ l).trans subset_union_left).trans
        (((subset_iUnion _ j).trans subset_union_right).trans (hGkeep_caps_sub t))
    · exact ((subset_iUnion _ l).trans subset_union_right).trans
        (((subset_iUnion _ j).trans subset_union_right).trans (hGkeep_caps_sub t))
  have hCapLeaf_open_in : ∀ idx : LeafIdx,
      (capLeaf idx).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ (G_keep idx.1).openCapsCarrier := by
    rintro ⟨t, j, (l | l) | (l | l)⟩ y hy
    · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hy⟩)⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hy⟩)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hy⟩)⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hy⟩)⟩)
  have hbLeaf_in_body : ∀ idx : LeafIdx, Set.range (bLeaf idx).map ⊆ (G_keep idx.1).bodyCarrier := by
    rintro ⟨t, j, (l | l) | (l | l)⟩ y hy
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (((G_keep t).childA j).stage.toThickened.basisA_subset l hy))⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (((G_keep t).childA j).stage.toThickened.basisB_subset l hy))⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (((G_keep t).childB j).stage.toThickened.basisA_subset l hy))⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl (((G_keep t).childB j).stage.toThickened.basisB_subset l hy))⟩)
  have hCapLeaf_self : ∀ (idx : LeafIdx) (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (capLeaf idx).disc) (discCoreMap4D (capLeaf idx).disc) x.1 y.1 := by
    rintro ⟨t, j, (l | l) | (l | l)⟩ x y hxy hEq
    · have hc := (p181_grope2_subGrope0_leaf_core_eq (G_out t) (hρk0 t) (hρk32 t) hα0_2 j).1 l
      have hfun : discCoreMap4D (capLeaf ⟨t, j, Sum.inl (Sum.inl l)⟩).disc =
          discCoreMap4D (gropeLeafCap (G_out t) ⟨j, Sum.inl ⟨l, Sum.inl ()⟩⟩).disc := funext hc
      rw [hfun] at hEq ⊢
      exact hGout_leaf_tr t ⟨j, Sum.inl ⟨l, Sum.inl ()⟩⟩ x y hxy (by simpa only [discCoreMap4D_eq_core] using hEq) hEq
    · have hc := (p181_grope2_subGrope0_leaf_core_eq (G_out t) (hρk0 t) (hρk32 t) hα0_2 j).2.1 l
      have hfun : discCoreMap4D (capLeaf ⟨t, j, Sum.inl (Sum.inr l)⟩).disc =
          discCoreMap4D (gropeLeafCap (G_out t) ⟨j, Sum.inl ⟨l, Sum.inr ()⟩⟩).disc := funext hc
      rw [hfun] at hEq ⊢
      exact hGout_leaf_tr t ⟨j, Sum.inl ⟨l, Sum.inr ()⟩⟩ x y hxy (by simpa only [discCoreMap4D_eq_core] using hEq) hEq
    · have hc := (p181_grope2_subGrope0_leaf_core_eq (G_out t) (hρk0 t) (hρk32 t) hα0_2 j).2.2.1 l
      have hfun : discCoreMap4D (capLeaf ⟨t, j, Sum.inr (Sum.inl l)⟩).disc =
          discCoreMap4D (gropeLeafCap (G_out t) ⟨j, Sum.inr ⟨l, Sum.inl ()⟩⟩).disc := funext hc
      rw [hfun] at hEq ⊢
      exact hGout_leaf_tr t ⟨j, Sum.inr ⟨l, Sum.inl ()⟩⟩ x y hxy (by simpa only [discCoreMap4D_eq_core] using hEq) hEq
    · have hc := (p181_grope2_subGrope0_leaf_core_eq (G_out t) (hρk0 t) (hρk32 t) hα0_2 j).2.2.2 l
      have hfun : discCoreMap4D (capLeaf ⟨t, j, Sum.inr (Sum.inr l)⟩).disc =
          discCoreMap4D (gropeLeafCap (G_out t) ⟨j, Sum.inr ⟨l, Sum.inr ()⟩⟩).disc := funext hc
      rw [hfun] at hEq ⊢
      exact hGout_leaf_tr t ⟨j, Sum.inr ⟨l, Sum.inr ()⟩⟩ x y hxy (by simpa only [discCoreMap4D_eq_core] using hEq) hEq
  -- Step 4: Execute `p1bStep3_symContract_seq_pushOff_4d` across all `Idx3` AND all `LeafIdx` simultaneously!
  obtain ⟨Δ_fin, D_push, hΔ_UZ, hΔ_rng, _, hΔ_pw, _, _, _, hDpush_rng, hDpush_open, hDpush_disj_Δ, _⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := Fintype.card Idx3)
      (K := fun _ => K_obs) (b := fun i => b3 (e3 i)) (S := fun i => (G3 (e3 i)).stage)
      (C_A := fun i r => (G3 (e3 i)).childA r) (C_B := fun i r => (G3 (e3 i)).childB r)
      (fun i₁ i₂ hne => hS3_pw (e3.injective.ne hne))
      (fun i r i' => hTopen_disj_Tbody.mono (hC3_sub_Topen (e3 i) false r) ((hS3_sub_Tcbody (e3 i')).trans (hTc_body (e3 i').1)))
      (fun i r i' => hTopen_disj_Tbody.mono (hC3_sub_Topen (e3 i) true r) ((hS3_sub_Tcbody (e3 i')).trans (hTc_body (e3 i').1)))
      Ω_dual hΩ_open (fun _ => hΩ_obs) Z_all hZall_cl
      (fun i => hS3_UZ (e3 i)) (fun i r => hC3_UZ (e3 i) false r) (fun i r => hC3_UZ (e3 i) true r)
      (m := Fintype.card LeafIdx) (K_D := fun _ => K_obs)
      (b_D := fun q => bLeaf (eLeaf q)) (fun q => capLeaf (eLeaf q))
      (fun q => hCapLeaf_self (eLeaf q))
      (fun q i => Disjoint.union_left
        ((hGout_caps_disj_bodyD (eLeaf q).1).mono
          (((capLeaf (eLeaf q)).disc.range_core_subset).trans (hCapLeaf_in_caps _))
          (((hS3_sub_Tcbody (e3 i)).trans (hTc_body (e3 i).1)).trans subset_union_left))
        ((hGkeep_disj_TextD (eLeaf q).1).mono (hbLeaf_in_body _)
          (((hS3_sub_Tcbody (e3 i)).trans (hTc_body (e3 i).1)).trans (subset_union_left.trans subset_union_left))))
      (fun _ => hΩ_obs)
      (fun i r q => (hGkeep_disj_TextD (eLeaf q).1).symm.mono
        (((hC3_sub_Topen (e3 i) false r).trans hTopen_sub_caps).trans (subset_union_right.trans subset_union_left))
        (hbLeaf_in_body _))
      (fun i r q => (hGkeep_disj_TextD (eLeaf q).1).symm.mono
        (((hC3_sub_Topen (e3 i) true r).trans hTopen_sub_caps).trans (subset_union_right.trans subset_union_left))
        (hbLeaf_in_body _))
  -- Step 5: Reassemble `M_slots` pairwise-disjoint height-2 gropes `T_ext2 q`!
  let Δ_idx (p : Idx3) : SmoothCap4D (b3 p) := (e3.apply_symm_apply p) ▸ Δ_fin (e3.symm p)
  have hΔ_fr : ∀ p : Idx3, (Δ_idx p).disc.framing = (Δ_fin (e3.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ : Idx3 => K_obs) (b_D := b3) (e3.apply_symm_apply p) (Δ_fin (e3.symm p))
  have hS1_sub_Z12q : ∀ q x, (G1_copy q x).stage.toThickened.thickening ⊆ Z12_q q := by
    intro q x; cases x with
    | inl j =>
      exact (subset_iUnion (fun k => ((T_copy q).childA k).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left)
    | inr j =>
      exact (subset_iUnion (fun k => ((T_copy q).childB k).stage.toThickened.thickening) j).trans
        subset_union_right
  have hbody1_eq : ∀ q x,
      (G1_copy q x).stage.toThickened.thickening ∪
        (⋃ l : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisA l).map) ∪
        (⋃ l : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisB l).map) =
        (G1_copy q x).stage.toThickened.thickening := fun q x =>
    Subset.antisymm (union_subset (union_subset Subset.rfl (iUnion_subset (G1_copy q x).stage.toThickened.basisA_subset))
      (iUnion_subset (G1_copy q x).stage.toThickened.basisB_subset)) (subset_union_left.trans subset_union_left)
  let G1' (q : Fin M_slots) (x : Idx1 q) : SmoothModelGrope4D (b1 q x) 1 :=
    { stage := (G1_copy q x).stage
      childA := fun l => Δ_idx ⟨q, x, Sum.inl l⟩
      childB := fun l => Δ_idx ⟨q, x, Sum.inr l⟩
      childA_inter_stage := fun l => inter_eq_left.mpr ((G1_copy q x).stage.toThickened.basisA_subset l)
      childB_inter_stage := fun l => inter_eq_left.mpr ((G1_copy q x).stage.toThickened.basisB_subset l)
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, false) ≠ (l₂, false) from fun h => hne (by cases h; rfl))
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, false) ≠ (l₂, true) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, true) ≠ (l₂, false) from by simp)
        · exact p1bStep3_torusBasis_pw_disjoint (G1_copy q x).stage (show (l₁, true) ≠ (l₂, true) from fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · change Disjoint ((Δ_idx ⟨q, x, Sum.inl l⟩).disc.framing '' _)
            ((G1_copy q x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisB r).map))
          rw [hbody1_eq q x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS1_sub_Z12q q x hS⟩)))
        · change Disjoint ((Δ_idx ⟨q, x, Sum.inr l⟩).disc.framing '' _)
            ((G1_copy q x).stage.toThickened.thickening ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisA r).map) ∪
              (⋃ r : Fin (G1_copy q x).stage.toThickened.genus, Set.range ((G1_copy q x).stage.toThickened.basisB r).map))
          rw [hbody1_eq q x, hΔ_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hS1_sub_Z12q q x hS⟩))) }
  have hG1'_body : ∀ q x, SmoothModelGrope4D.bodyCarrier (G1' q x) = (G1_copy q x).stage.toThickened.thickening :=
    fun q x => hbody1_eq q x
  have hT2_body_raw : ∀ q : Fin M_slots,
      (T_copy q).stage.toThickened.thickening ∪
        (⋃ j : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j))) ∪
        (⋃ j : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j))) = Z12_q q := fun q => by
    simp only [hG1'_body]; rfl
  let T_ext2 (q : Fin M_slots) : SmoothModelGrope4D (b_q q) 2 :=
    { stage := (T_copy q).stage
      childA := fun j => G1' q (Sum.inl j)
      childB := fun j => G1' q (Sum.inr j)
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl j)) ∩ _ = _
        rw [hG1'_body q (Sum.inl j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((T_copy q).childA_inter_stage j).subset)
          (subset_inter ((T_copy q).childA j).stage.toThickened.bdry_subset ((T_copy q).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr j)) ∩ _ = _
        rw [hG1'_body q (Sum.inr j)]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (subset_union_left.trans subset_union_left)).trans ((T_copy q).childB_inter_stage j).subset)
          (subset_inter ((T_copy q).childB j).stage.toThickened.bdry_subset ((T_copy q).stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact ((T_copy q).child_body_pw hne).mono
            ((hG1'_body q (Sum.inl j₁)).le.trans (subset_union_left.trans subset_union_left))
            ((hG1'_body q (Sum.inl j₂)).le.trans (subset_union_left.trans subset_union_left))
        · exact ((T_copy q).child_body_pw hne).mono
            ((hG1'_body q (Sum.inl j₁)).le.trans (subset_union_left.trans subset_union_left))
            ((hG1'_body q (Sum.inr j₂)).le.trans (subset_union_left.trans subset_union_left))
        · exact ((T_copy q).child_body_pw hne).mono
            ((hG1'_body q (Sum.inr j₁)).le.trans (subset_union_left.trans subset_union_left))
            ((hG1'_body q (Sum.inl j₂)).le.trans (subset_union_left.trans subset_union_left))
        · exact ((T_copy q).child_body_pw hne).mono
            ((hG1'_body q (Sum.inr j₁)).le.trans (subset_union_left.trans subset_union_left))
            ((hG1'_body q (Sum.inr j₂)).le.trans (subset_union_left.trans subset_union_left))
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' q (Sum.inl j)))
            ((T_copy q).stage.toThickened.thickening ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl r))) ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr r))))
          rw [hT2_body_raw q]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · change Disjoint ((Δ_idx ⟨q, Sum.inl j, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩)))
          · change Disjoint ((Δ_idx ⟨q, Sum.inl j, Sum.inr l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩)))
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G1' q (Sum.inr j)))
            ((T_copy q).stage.toThickened.thickening ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inl r))) ∪
              (⋃ r : Fin (T_copy q).stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G1' q (Sum.inr r))))
          rw [hT2_body_raw q]
          refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · change Disjoint ((Δ_idx ⟨q, Sum.inr j, Sum.inl l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩)))
          · change Disjoint ((Δ_idx ⟨q, Sum.inr j, Sum.inr l⟩).disc.framing '' _) _; rw [hΔ_fr]
            exact Set.disjoint_left.mpr fun _ hy hZ => (hΔ_UZ _ hy).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hZ⟩))) }
  have hT2_body : ∀ q, (T_ext2 q).bodyCarrier = Z12_q q := hT2_body_raw
  have hT2_caps_sub : ∀ q, (T_ext2 q).capsCarrier ⊆
      ⋃ (x : Idx1 q) (y : Fin (G1_copy q x).stage.toThickened.genus ⊕ Fin (G1_copy q x).stage.toThickened.genus),
        Set.range (Δ_idx ⟨q, x, y⟩).disc.framing := by
    intro q z hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
      · rcases mem_iUnion.mp hAA with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hAB with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inl j, Sum.inr l, hl⟩
    · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
      · rcases mem_iUnion.mp hBA with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inl l, hl⟩
      · rcases mem_iUnion.mp hBB with ⟨l, hl⟩; exact mem_iUnion₂.mpr ⟨Sum.inr j, Sum.inr l, hl⟩
  have hT2_open_sub : ∀ q, (T_ext2 q).openCapsCarrier ⊆ Ω_dual \ Z_all := by
    intro q z hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
      · rcases mem_iUnion.mp hAA with ⟨l, hl⟩
        have hl' : z ∈ (Δ_idx ⟨q, Sum.inl j, Sum.inl l⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hl
        rw [hΔ_fr] at hl'; exact hΔ_UZ _ hl'
      · rcases mem_iUnion.mp hAB with ⟨l, hl⟩
        have hl' : z ∈ (Δ_idx ⟨q, Sum.inl j, Sum.inr l⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hl
        rw [hΔ_fr] at hl'; exact hΔ_UZ _ hl'
    · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
      · rcases mem_iUnion.mp hBA with ⟨l, hl⟩
        have hl' : z ∈ (Δ_idx ⟨q, Sum.inr j, Sum.inl l⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hl
        rw [hΔ_fr] at hl'; exact hΔ_UZ _ hl'
      · rcases mem_iUnion.mp hBB with ⟨l, hl⟩
        have hl' : z ∈ (Δ_idx ⟨q, Sum.inr j, Sum.inr l⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hl
        rw [hΔ_fr] at hl'; exact hΔ_UZ _ hl'
  have hT2_UZ : ∀ q, (T_ext2 q).carrier ⊆ Ω_dual \ Z_bad := by
    intro q z hz
    rcases hz with hB | hC
    · rw [hT2_body q] at hB; exact hText_UZ (Or.inl (hTc_body q (hZ12q_sub_Tc q hB)))
    · rcases mem_iUnion₂.mp (hT2_caps_sub q hC) with ⟨x, y, hxy⟩
      rw [hΔ_fr] at hxy
      rcases hΔ_rng _ hxy with hUZ | hb
      · exact ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl (Or.inl hZ)))⟩
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa only [e3.apply_symm_apply] using hb
        have hzB : z ∈ T_ext.bodyCarrier :=
          hTc_body q (hS3_sub_Tcbody ⟨q, x, y⟩ ((G3 ⟨q, x, y⟩).stage.toThickened.bdry_subset hb'))
        exact hText_UZ (Or.inl hzB)
  have hT2_disj_Gkeep : ∀ q t, Disjoint (T_ext2 q).carrier (G_keep t).bodyCarrier := by
    intro q t; rw [Set.disjoint_left]; intro z hzT hzGk
    rcases hzT with hB | hC
    · rw [hT2_body q] at hB
      exact Set.disjoint_left.mp (hGkeep_disj_TextD t) hzGk (Or.inl (Or.inl (hTc_body q (hZ12q_sub_Tc q hB))))
    · rcases mem_iUnion₂.mp (hT2_caps_sub q hC) with ⟨x, y, hxy⟩
      rw [hΔ_fr] at hxy
      rcases hΔ_rng _ hxy with hUZ | hb
      · exact hUZ.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t, hzGk⟩))))
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa only [e3.apply_symm_apply] using hb
        have hzB : z ∈ T_ext.bodyCarrier :=
          hTc_body q (hS3_sub_Tcbody ⟨q, x, y⟩ ((G3 ⟨q, x, y⟩).stage.toThickened.bdry_subset hb'))
        exact Set.disjoint_left.mp (hGkeep_disj_TextD t) hzGk (Or.inl (Or.inl hzB))
  have hD2_open_disj_T2 : ∀ q,
      Disjoint ((D_ext2 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (T_ext2 q).carrier := by
    intro q; rw [Set.disjoint_left]; intro z hzD hzT
    rcases hzT with hB | hC
    · rw [hT2_body q] at hB
      exact Set.disjoint_left.mp hDext_open_disj_Text (hD2_open q hzD) (Or.inl (hTc_body q (hZ12q_sub_Tc q hB)))
    · rcases mem_iUnion₂.mp (hT2_caps_sub q hC) with ⟨x, y, hxy⟩
      rw [hΔ_fr] at hxy
      rcases hΔ_rng _ hxy with hUZ | hb
      · exact hUZ.2 (Or.inr (hD2_rng q (image_subset_range _ _ hzD)))
      · have hb' : z ∈ Set.range (b3 ⟨q, x, y⟩).map := by simpa only [e3.apply_symm_apply] using hb
        exact Set.disjoint_left.mp hDext_open_disj_Text (hD2_open q hzD)
          (Or.inl (hTc_body q (hS3_sub_Tcbody ⟨q, x, y⟩ ((G3 ⟨q, x, y⟩).stage.toThickened.bdry_subset hb'))))
  have hT2_open_disj_D2 : ∀ q, Disjoint (T_ext2 q).openCapsCarrier (Set.range (D_ext2 q).disc.framing) :=
    fun q => Set.disjoint_left.mpr fun _ ho hD => (hT2_open_sub q ho).2 (Or.inr (hD2_rng q hD))
  have hT2_caps_disj_other : ∀ {q₁ q₂ : Fin M_slots}, q₁ ≠ q₂ →
      Disjoint (T_ext2 q₁).capsCarrier ((T_ext2 q₂).bodyCarrier ∪ Set.range (D_ext2 q₂).disc.framing) := by
    intro q₁ q₂ hne; rw [Set.disjoint_left]; intro z hC1 h2
    rcases mem_iUnion₂.mp (hT2_caps_sub q₁ hC1) with ⟨x, y, hxy⟩
    rw [hΔ_fr] at hxy
    rcases hΔ_rng _ hxy with hUZ | hb
    · rcases h2 with hB2 | hM2
      · rw [hT2_body q₂] at hB2; exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q₂, hB2⟩)))
      · exact hUZ.2 (Or.inr (hD2_rng q₂ hM2))
    · have hb' : z ∈ Set.range (b3 ⟨q₁, x, y⟩).map := by simpa only [e3.apply_symm_apply] using hb
      have hz1 : z ∈ (T_copy q₁).bodyCarrier := hS3_sub_Tcbody ⟨q₁, x, y⟩ ((G3 ⟨q₁, x, y⟩).stage.toThickened.bdry_subset hb')
      rcases h2 with hB2 | hM2
      · rw [hT2_body q₂] at hB2
        exact Set.disjoint_left.mp (hTc_pw hne) hz1 (hZ12q_sub_Tc q₂ hB2)
      · rcases hM2 with ⟨u, huEq⟩
        by_cases hu : (u.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp hDext_open_disj_Text (hD2_open q₂ ⟨u, hu, huEq⟩) (Or.inl (hTc_body q₁ hz1))
        · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
          let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
          exact Set.disjoint_left.mp (hTc_pw hne) hz1
            ((subset_union_left.trans subset_union_left)
              ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((D_ext2 q₂).disc.agrees_boundary qu).symm.trans huEq⟩))
  have hT2_pw : Pairwise fun q₁ q₂ : Fin M_slots =>
      Disjoint ((T_ext2 q₁).carrier ∪ Set.range (D_ext2 q₁).disc.framing)
        ((T_ext2 q₂).carrier ∪ Set.range (D_ext2 q₂).disc.framing) := by
    intro q₁ q₂ hne
    have hcaps_pw : Disjoint (T_ext2 q₁).capsCarrier (T_ext2 q₂).capsCarrier :=
      Disjoint.mono (hT2_caps_sub q₁) (hT2_caps_sub q₂)
        (disjoint_iUnion₂_left.mpr fun x₁ y₁ => disjoint_iUnion₂_right.mpr fun x₂ y₂ => by
          rw [hΔ_fr, hΔ_fr]; exact hΔ_pw (e3.symm.injective.ne fun h => hne (congrArg Sigma.fst h)))
    have hB1_M2 : Disjoint (T_ext2 q₁).bodyCarrier (Set.range (D_ext2 q₂).disc.framing) := by
      rw [hT2_body q₁, Set.disjoint_left]; rintro z hz1 ⟨u, rfl⟩
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hDext_open_disj_Text (hD2_open q₂ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₁ (hZ12q_sub_Tc q₁ hz1)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne) (hZ12q_sub_Tc q₁ hz1)
          ((subset_union_left.trans subset_union_left)
            ((T_copy q₂).stage.toThickened.bdry_subset ⟨qu, ((D_ext2 q₂).disc.agrees_boundary qu).symm⟩))
    have hB2_M1 : Disjoint (Set.range (D_ext2 q₁).disc.framing) (T_ext2 q₂).bodyCarrier := by
      rw [hT2_body q₂, Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hz2
      by_cases hu : (u.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hDext_open_disj_Text (hD2_open q₁ ⟨u, hu, rfl⟩)
          (Or.inl (hTc_body q₂ (hZ12q_sub_Tc q₂ hz2)))
      · have hu1 : ‖(u.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.1.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (hTc_pw hne)
          ((subset_union_left.trans subset_union_left)
            ((T_copy q₁).stage.toThickened.bdry_subset ⟨qu, ((D_ext2 q₁).disc.agrees_boundary qu).symm⟩))
          (hZ12q_sub_Tc q₂ hz2)
    have hB_pw : Disjoint (T_ext2 q₁).bodyCarrier (T_ext2 q₂).bodyCarrier := by
      rw [hT2_body q₁, hT2_body q₂]; exact (hTc_pw hne).mono (hZ12q_sub_Tc q₁) (hZ12q_sub_Tc q₂)
    exact Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_right (Disjoint.union_right hB_pw ((hT2_caps_disj_other hne.symm).mono_right subset_union_left).symm) hB1_M2)
        (Disjoint.union_right (Disjoint.union_right ((hT2_caps_disj_other hne).mono_right subset_union_left) hcaps_pw)
          ((hT2_caps_disj_other hne).mono_right subset_union_right)))
      (Disjoint.union_right (Disjoint.union_right hB2_M1 ((hT2_caps_disj_other hne.symm).mono_right subset_union_right).symm) (hD2_pw hne))
  -- Step 6: Rebuild pushed height-2 gropes `G_push t` (identical body to `G_keep t`, leaf caps = `D_push`)!
  let capP (idx : LeafIdx) : SmoothCap4D (bLeaf idx) := (eLeaf.apply_symm_apply idx) ▸ D_push (eLeaf.symm idx)
  have hCapP_fr : ∀ idx : LeafIdx, (capP idx).disc.framing = (D_push (eLeaf.symm idx)).disc.framing := fun idx =>
    p1bStep3_cap_transport_framing (K_D := fun _ : LeafIdx => K_obs) (b_D := bLeaf)
      (eLeaf.apply_symm_apply idx) (D_push (eLeaf.symm idx))
  have hCapP_rng : ∀ idx : LeafIdx, Set.range (capP idx).disc.framing ⊆
      Set.range (capLeaf idx).disc.framing ∪ ((Ω_dual \ Z_all) \ ⋃ i : Fin (Fintype.card Idx3), Set.range (Δ_fin i).disc.framing) := fun idx => by
    have hEq_rng : Set.range (capLeaf (eLeaf (eLeaf.symm idx))).disc.framing = Set.range (capLeaf idx).disc.framing :=
      congrArg (fun i : LeafIdx => Set.range (capLeaf i).disc.framing) (eLeaf.apply_symm_apply idx)
    rw [hCapP_fr idx, ← hEq_rng]; exact hDpush_rng (eLeaf.symm idx)
  have hCapP_open : ∀ idx : LeafIdx,
      (capP idx).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((capLeaf idx).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          ((Ω_dual \ Z_all) \ ⋃ i : Fin (Fintype.card Idx3), Set.range (Δ_fin i).disc.framing) := fun idx => by
    have hEq_open : (capLeaf (eLeaf (eLeaf.symm idx))).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        (capLeaf idx).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      congrArg (fun i : LeafIdx => (capLeaf i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (eLeaf.apply_symm_apply idx)
    rw [hCapP_fr idx, ← hEq_open]; exact hDpush_open (eLeaf.symm idx)
  have hCapP_disj_T2 : ∀ (idx : LeafIdx) (q : Fin M_slots),
      Disjoint (Set.range (capP idx).disc.framing) (T_ext2 q).carrier := fun idx q => by
    rw [Set.disjoint_left]; intro z hzP hzT
    rcases hzT with hB | hC
    · rw [hT2_body q] at hB
      rcases hCapP_rng idx hzP with hL | hU
      · exact Set.disjoint_left.mp (hGout_caps_disj_bodyD idx.1) (hCapLeaf_in_caps idx hL)
          (Or.inl (hTc_body q (hZ12q_sub_Tc q hB)))
      · exact hU.1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hB⟩)))
    · rcases mem_iUnion₂.mp (hT2_caps_sub q hC) with ⟨x, y, hxy⟩
      rw [hΔ_fr] at hxy
      rw [hCapP_fr idx] at hzP
      exact Set.disjoint_left.mp (hDpush_disj_Δ (eLeaf.symm idx) (e3.symm ⟨q, x, y⟩)) hzP hxy
  have hCapP_open_disj_body : ∀ (idx : LeafIdx) (t' : ι),
      Disjoint ((capP idx).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G_keep t').bodyCarrier := by
    intro idx t'
    refine Disjoint.mono_left (hCapP_open idx) (Disjoint.union_left ?_ ?_)
    · by_cases hteq : idx.1 = t'
      · subst hteq
        exact (p1bStep3_grope_openCaps_disj_body (G_keep idx.1)).mono_left (hCapLeaf_open_in idx)
      · exact (hGout_pw hteq).mono
          ((hCapLeaf_open_in idx).trans ((hGkeep_open_sub idx.1).trans
            ((p181_openCapsCarrier_sub_capsCarrier (G_out idx.1)).trans subset_union_right)))
          ((hGkeep_body_sub t').trans subset_union_left)
    · exact Set.disjoint_left.mpr fun _ hU hB => hU.1.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t', hB⟩))))
  let G_push (t : ι) : SmoothModelGrope4D (b_keep t) 2 :=
    { stage := (G_keep t).stage
      childA := fun j =>
        { stage := ((G_keep t).childA j).stage
          childA := fun l => capP ⟨t, j, Sum.inl (Sum.inl l)⟩
          childB := fun l => capP ⟨t, j, Sum.inl (Sum.inr l)⟩
          childA_inter_stage := ((G_keep t).childA j).childA_inter_stage
          childB_inter_stage := ((G_keep t).childA j).childB_inter_stage
          child_body_pw := ((G_keep t).childA j).child_body_pw
          child_openCaps_disj_body := fun x => by
            have hsub : SmoothModelGrope4D.bodyCarrier (h := 1) ((G_keep t).childA j) ⊆ (G_keep t).bodyCarrier :=
              (subset_iUnion (fun i => SmoothModelGrope4D.bodyCarrier (h := 1) ((G_keep t).childA i)) j).trans
                (subset_union_right.trans subset_union_left)
            cases x with
            | inl l => exact (hCapP_open_disj_body ⟨t, j, Sum.inl (Sum.inl l)⟩ t).mono_right hsub
            | inr l => exact (hCapP_open_disj_body ⟨t, j, Sum.inl (Sum.inr l)⟩ t).mono_right hsub }
      childB := fun j =>
        { stage := ((G_keep t).childB j).stage
          childA := fun l => capP ⟨t, j, Sum.inr (Sum.inl l)⟩
          childB := fun l => capP ⟨t, j, Sum.inr (Sum.inr l)⟩
          childA_inter_stage := ((G_keep t).childB j).childA_inter_stage
          childB_inter_stage := ((G_keep t).childB j).childB_inter_stage
          child_body_pw := ((G_keep t).childB j).child_body_pw
          child_openCaps_disj_body := fun x => by
            have hsub : SmoothModelGrope4D.bodyCarrier (h := 1) ((G_keep t).childB j) ⊆ (G_keep t).bodyCarrier :=
              (subset_iUnion (fun i => SmoothModelGrope4D.bodyCarrier (h := 1) ((G_keep t).childB i)) j).trans
                subset_union_right
            cases x with
            | inl l => exact (hCapP_open_disj_body ⟨t, j, Sum.inr (Sum.inl l)⟩ t).mono_right hsub
            | inr l => exact (hCapP_open_disj_body ⟨t, j, Sum.inr (Sum.inr l)⟩ t).mono_right hsub }
      childA_inter_stage := (G_keep t).childA_inter_stage
      childB_inter_stage := (G_keep t).childB_inter_stage
      child_body_pw := (G_keep t).child_body_pw
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j =>
          exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t, j, Sum.inl (Sum.inl l)⟩ t)
            (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t, j, Sum.inl (Sum.inr l)⟩ t)
        | inr j =>
          exact Disjoint.union_left
            (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t, j, Sum.inr (Sum.inl l)⟩ t)
            (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t, j, Sum.inr (Sum.inr l)⟩ t) }
  -- Step 7: Contract `G_push` (`2 → 1 → 0_bal`) inside `Ω_dual \ Z_pos`!
  let Z_pos : Set M :=
    Z_bad ∪ (⋃ q : Fin M_slots, (T_ext2 q).carrier) ∪ Set.range D_ext.disc.framing
  have hZpos_cl : IsClosed Z_pos :=
    (hZbad_cl.union (isCompact_iUnion fun q =>
      (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext2 q)).union
        (SmoothModelGrope4D.isCompact_capsCarrier (T_ext2 q))).isClosed).union
      (isCompact_range D_ext.disc.framing.continuous).isClosed
  have hGpush_sub_pos : ∀ t, (G_push t).carrier \ Set.range (b_keep t).map ⊆ Ω_dual \ Z_pos := by
    rintro t y ⟨hy, hnbk⟩
    rcases hy with hyB | hyC
    · have hnb : y ∉ Set.range (b_out t).map := fun hbo => by
        have hmem : y ∈ (G_keep t).bodyCarrier ∩ Set.range (b_out t).map := ⟨hyB, hbo⟩
        rw [((G_out t).subGrope hα0_2 (hρk0 t) (hρk32 t)).2.2.2.2] at hmem
        exact hnbk hmem
      have hUZ := hGout_car_sub t ⟨Or.inl (hGkeep_body_sub t hyB), hnb⟩
      refine ⟨hUZ.1, ?_⟩
      rintro ((hZ | hT2) | hD)
      · exact hUZ.2 hZ
      · rcases mem_iUnion.mp hT2 with ⟨q, hq⟩
        exact Set.disjoint_left.mp (hT2_disj_Gkeep q t) hq hyB
      · exact Set.disjoint_left.mp (hGkeep_disj_TextD t) hyB (Or.inr hD)
    · have hCapIdx : ∃ idx : LeafIdx, idx.1 = t ∧ y ∈ Set.range (capP idx).disc.framing := by
        rcases hyC with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j, hAA | hAB⟩
          · rcases mem_iUnion.mp hAA with ⟨l, hl⟩; exact ⟨⟨t, j, Sum.inl (Sum.inl l)⟩, rfl, hl⟩
          · rcases mem_iUnion.mp hAB with ⟨l, hl⟩; exact ⟨⟨t, j, Sum.inl (Sum.inr l)⟩, rfl, hl⟩
        · rcases mem_iUnion.mp hB with ⟨j, hBA | hBB⟩
          · rcases mem_iUnion.mp hBA with ⟨l, hl⟩; exact ⟨⟨t, j, Sum.inr (Sum.inl l)⟩, rfl, hl⟩
          · rcases mem_iUnion.mp hBB with ⟨l, hl⟩; exact ⟨⟨t, j, Sum.inr (Sum.inr l)⟩, rfl, hl⟩
      rcases hCapIdx with ⟨idx, ht_eq, hyP⟩
      rcases hCapP_rng idx hyP with hLeaf | hU
      · have hyC_out : y ∈ (G_out t).capsCarrier := ht_eq ▸ hCapLeaf_in_caps idx hLeaf
        have hnb : y ∉ Set.range (b_out t).map :=
          Set.disjoint_left.mp (p1bStep3_p181_height2_capsCarrier_disj_bdy (G_out t)) hyC_out
        have hUZ := hGout_car_sub t ⟨Or.inr hyC_out, hnb⟩
        refine ⟨hUZ.1, ?_⟩
        rintro ((hZ | hT2) | hD)
        · exact hUZ.2 hZ
        · rcases mem_iUnion.mp hT2 with ⟨q, hq⟩
          exact Set.disjoint_left.mp (hCapP_disj_T2 idx q) hyP hq
        · exact Set.disjoint_left.mp (hGout_caps_disj_bodyD t) hyC_out (Or.inr hD)
      · refine ⟨hU.1.1, ?_⟩
        rintro ((hZ | hT2) | hD)
        · exact hU.1.2 (Or.inl (Or.inl (Or.inl hZ)))
        · rcases mem_iUnion.mp hT2 with ⟨q, hq⟩
          exact Set.disjoint_left.mp (hCapP_disj_T2 idx q) hyP hq
        · exact hU.1.2 (Or.inr hD)
  have hGpush_open_disj_body : ∀ t₁ t₂ : ι, Disjoint (G_push t₁).openCapsCarrier (G_push t₂).bodyCarrier := fun t₁ t₂ => by
    refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) (disjoint_iUnion_left.mpr fun j => ?_)
    · exact Disjoint.union_left
        (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t₁, j, Sum.inl (Sum.inl l)⟩ t₂)
        (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t₁, j, Sum.inl (Sum.inr l)⟩ t₂)
    · exact Disjoint.union_left
        (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t₁, j, Sum.inr (Sum.inl l)⟩ t₂)
        (disjoint_iUnion_left.mpr fun l => hCapP_open_disj_body ⟨t₁, j, Sum.inr (Sum.inr l)⟩ t₂)
  obtain ⟨Δ_pos, r_col, hrcol, hΔ_col, hΔ_open, hΔ_rng_pos, hΔ_pw_pos, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3_height2_family_balanced_contract orient G_push
      (fun t₁ t₂ hne => (hGout_pw hne).mono ((hGkeep_body_sub t₁).trans subset_union_left)
        ((hGkeep_body_sub t₂).trans subset_union_left))
      hGpush_open_disj_body Ω_dual hΩ_open hΩ_obs Z_pos hZpos_cl hGpush_sub_pos
  -- Step 8: Restore exact outer collar germ on each `Δ_pos t`!
  choose b_F F_cap hF_core hF_cm hF_germ using fun t : ι =>
    p1bStep3_p181_restore_subDisc0_collar_germ (G_out t) (hρk0 t) (hρk32 t) hα0_2 hα0_16
      (Δ_pos t) (hrcol t) (hΔ_col t)
  have hF_dp_open : ∀ (t : ι) (u v : Euc2), u ∈ ClosedD2 → v ∈ ClosedD2 → u ≠ v →
      discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro t u v hu hv hne hEq
    have hlt : ∀ a b : Euc2, a ∈ ClosedD2 → b ∈ ClosedD2 → a ≠ b →
        discCoreMap4D (F_cap t).disc a = discCoreMap4D (F_cap t).disc b → ‖a‖ < 1 := by
      intro a b ha hb hab habEq
      by_contra hge
      have ha1 : ‖a‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp ha) (not_lt.mp hge)
      let qa : attachingRegion := ⟨(⟨a, ha⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩
      by_cases hblt : ‖b‖ < 1
      · exact Set.disjoint_left.mp (F_cap t).open_disj_bdy
          ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hblt,
            (discCoreMap4D_eq_core (F_cap t).disc ⟨b, hb⟩).symm.trans
              (habEq.symm.trans ((discCoreMap4D_eq_core (F_cap t).disc ⟨a, ha⟩).trans
                ((F_cap t).disc.agrees_boundary qa)))⟩ ⟨qa, rfl⟩
      · have hb1 : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hb) (not_lt.mp hblt)
        let qb : attachingRegion := ⟨(⟨b, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hb1⟩
        have hbEq : (b_F t).map qa = (b_F t).map qb :=
          ((F_cap t).disc.agrees_boundary qa).symm.trans
            ((discCoreMap4D_eq_core (F_cap t).disc ⟨a, ha⟩).symm.trans
              (habEq.trans ((discCoreMap4D_eq_core (F_cap t).disc ⟨b, hb⟩).trans
                ((F_cap t).disc.agrees_boundary qb))))
        exact hab (congrArg (fun q : attachingRegion => q.1.1.1) ((b_F t).isEmbedding.injective hbEq))
    exact ⟨hlt u v hu hv hne hEq, hlt v u hv hu hne.symm hEq.symm⟩
  have hF_cm_nhds : ∀ (t : ι) (u : Euc2), ‖u‖ < 1 →
      discCoreMap4D (F_cap t).disc =ᶠ[𝓝 u] discCoreMap4D (Δ_pos t).disc := fun t u hu => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with w hw
    exact hF_cm t w hw
  have hF_bal : ∀ t : ι, discSelfInterSignSum orient (F_cap t).disc = 0 := fun t => by
    have hSet_eq : orderedDPSet4D (discCoreMap4D (F_cap t).disc) =
        orderedDPSet4D (discCoreMap4D (Δ_pos t).disc) := by
      ext ⟨u, v⟩; simp only [orderedDPSet4D, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu, hv, hne, hEq⟩
        refine ⟨hu, hv, hne, ?_⟩
        rw [discCoreMap4D_eq_core _ ⟨u, hu⟩, discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEq ⊢
        rwa [hF_core t, hF_core t] at hEq
      · rintro ⟨hu, hv, hne, hEq⟩
        refine ⟨hu, hv, hne, ?_⟩
        rw [discCoreMap4D_eq_core _ ⟨u, hu⟩, discCoreMap4D_eq_core _ ⟨v, hv⟩] at hEq ⊢
        rw [hF_core t, hF_core t]
        exact hEq
    have hfin_ord_Δ : (orderedDPSet4D (discCoreMap4D (Δ_pos t).disc)).Finite :=
      (fab2_orderedDPSet_finite_iff_dp_finite (Δ_pos t).disc).mp (hΔ_fin t)
    have hfin_ord_F : (orderedDPSet4D (discCoreMap4D (F_cap t).disc)).Finite := hSet_eq ▸ hfin_ord_Δ
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => (F_cap t).disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D (F_cap t).disc from rfl,
      dite_eq_left_of_eq_true (eq_true hfin_ord_F)]
    have hΔ_br : discSelfInterSignSum orient (Δ_pos t).disc =
        (∑ p ∈ hfin_ord_Δ.toFinset, manifoldTransverseSign4D orient
          (discCoreMap4D (Δ_pos t).disc) (discCoreMap4D (Δ_pos t).disc) p.1 p.2) / 2 := by
      unfold discSelfInterSignSum selfInterSignSum4D
      rw [show (fun x : Euc2 => (Δ_pos t).disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D (Δ_pos t).disc from rfl,
        dite_eq_left_of_eq_true (eq_true hfin_ord_Δ)]
    rw [← hΔ_bal t, hΔ_br]
    congr 1
    refine Finset.sum_congr (by ext p; simp [hSet_eq]) fun p hp => ?_
    have hmem : p ∈ orderedDPSet4D (discCoreMap4D (F_cap t).disc) := hSet_eq.symm ▸ hfin_ord_Δ.mem_toFinset.mp hp
    have hopen := hF_dp_open t p.1 p.2 hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2
    exact p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds orient
      (hF_cm_nhds t p.1 hopen.1) (hF_cm_nhds t p.2 hopen.2)
  refine ⟨α_h, ρ_h, hα_h, hρ_h0, hρ_h32, T_ext2, D_ext2, b_F, F_cap,
    hT2_UZ, fun q => hT2_body q ▸ (hZ12q_sub_Tc q).trans (hTc_body q),
    hD2_rng, hD2_inj, fun _ _ => rfl,
    (fun q₁ q₂ hEq => by
      by_contra hne
      have h1 := hsep hne
      rw [hEq, sub_self, abs_zero] at h1; linarith),
    hD2_open_disj_T2, hT2_open_disj_D2, hT2_pw,
    ?_, ?_, ?_, hF_germ, ?_, hF_dp_open, ?_, ?_, ?_, hF_bal⟩
  · -- Open core in `Ω_dual \ Z_bad`
    rintro t _ ⟨u, hu, rfl⟩
    rw [hF_core t u]
    have h1 := hΔ_open t ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
    exact ⟨h1.1, fun hZ => h1.2 (Or.inl (Or.inl hZ))⟩
  · -- Full core in `(Ω_dual \ Z_bad) ∪ range (b_out t).map`
    rintro t _ ⟨u, rfl⟩
    rw [hF_core t u]
    rcases hΔ_rng_pos t ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ with hUZ | hb
    · exact Or.inl ⟨hUZ.1, fun hZ => hUZ.2 (Or.inl (Or.inl hZ))⟩
    · rcases hb with ⟨q, hq⟩
      exact Or.inr ⟨subDiscAttachingCoord hα0_16 (hρk0 t) (hρk32 t) q, hq⟩
  · -- Full core disjoint from `(T_ext2 q).carrier ∪ range (D_ext2 q).disc.framing`!
    intro t q; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hq
    rw [hF_core t u] at hq
    rcases hΔ_rng_pos t ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ with hUZ | hb
    · rcases hq with hT | hD
      · exact hUZ.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨q, hT⟩)))
      · exact hUZ.2 (Or.inr (hD2_rng q hD))
    · have hmemB : (Δ_pos t).disc.core u ∈ (G_keep t).bodyCarrier :=
        SmoothModelGrope4D.bdry_subset_bodyCarrier (G_keep t) hb
      rcases hq with hT | hD
      · exact Set.disjoint_left.mp (hT2_disj_Gkeep q t) hT hmemB
      · exact Set.disjoint_left.mp (hGkeep_disj_TextD t) hmemB (Or.inr (hD2_rng q hD))
  · -- Pairwise core-disjoint `F_cap`
    intro t₁ t₂ hne; rw [Set.disjoint_left]; rintro _ ⟨u₁, rfl⟩ ⟨u₂, hEq⟩
    rw [hF_core t₁ u₁, hF_core t₂ u₂] at hEq
    exact Set.disjoint_left.mp (hΔ_pw_pos hne)
      ((Δ_pos t₁).disc.range_core_subset ⟨u₁, rfl⟩)
      ((Δ_pos t₂).disc.range_core_subset ⟨u₂, hEq⟩)
  · -- Self-transverse
    intro t u v hu hv hne hEq
    have hopen := hF_dp_open t u v hu hv hne hEq
    have hEqΔ : (Δ_pos t).disc.core ⟨u, hu⟩ = (Δ_pos t).disc.core ⟨v, hv⟩ := by
      rw [← hF_core t, ← hF_core t, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    have hsgn := hΔ_sign t ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h)) hEqΔ
    rw [← p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds orient
      (hF_cm_nhds t u hopen.1) (hF_cm_nhds t v hopen.2)] at hsgn
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsgn
  · -- Finite DP
    intro t; convert hΔ_fin t using 1; ext p; simp [hF_core t]
  · -- No triple
    intro t u v w hu hv hw h12 h13
    by_contra hnot; push Not at hnot
    have h12Δ : (Δ_pos t).disc.core ⟨u, hu⟩ = (Δ_pos t).disc.core ⟨v, hv⟩ := by
      rw [← hF_core t, ← hF_core t, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12
    have h13Δ : (Δ_pos t).disc.core ⟨u, hu⟩ = (Δ_pos t).disc.core ⟨w, hw⟩ := by
      rw [← hF_core t, ← hF_core t, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h13
    exact hΔ_nt t ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      (fun h => hnot.1 (congrArg Subtype.val h))
      (fun h => hnot.2.1 (congrArg Subtype.val h))
      (fun h => hnot.2.2 (congrArg Subtype.val h)) h12Δ h13Δ

end MultiSlotSplitAndFPlus

/-! ## Section 3 — On-Demand Height-2 Slot → `N` Balanced `P1BStep3SurfaceDualSpheres` -/

section OnDemandSlotSplit

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι_P : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι_P}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma p181_norm_zero_s_le_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by rw [euc2_norm_sq_expand]; simp
  nlinarith only [(abs_le.mp hs).1, (abs_le.mp hs).2, hsq, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

omit [SecondCountableTopology M] in
private lemma p181_F_transv_of_plane
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b_F : FramedDiskBoundary M K_obs}
    (F_patch : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    (z_patch : ClosedD2 → ℂ) (hz_cont : Continuous z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch x)))) :
    ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0 := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let K_pl : Set Euc2 := (complexToEuc2CLE_A8 ∘ z_patch) '' univ
  have hKpl_cpt : IsCompact K_pl :=
    isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp hz_cont)
  have hKpl_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ S.sites.planeChartSource := by
    rintro _ ⟨q, -, rfl⟩
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hrem := (hz_props q).1.2
    rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
    rw [S.sites.remainingPlane_iff] at hrem
    intro p hp hmem
    exact hrem p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))
  have hKpl_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨q, -, rfl⟩
    simp only [Function.comp_apply, complexToEuc2CLE_A8_norm]
    exact (mem_ball_zero_iff.mp (hz_props q).1.1).le
  obtain ⟨W_pl, inv_pl, r_norm, hr_pos, hWpl_o, hFWpl_o, hFpl_cd, hinv_cd, hleft, _, _, _, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt hKpl_src hKpl_disk
  intro α y x hx hEq hSign
  let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
  let u₀ : Euc2 := complexToEuc2CLE_A8 (z_patch xC)
  have hEq_core : discCoreMap4D F_patch x = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u₀, 0)) := by
    rw [discCoreMap4D_eq_core F_patch xC, (hz_props xC).2]
    unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
    simp [u₀]
  have hTr_pl : IsManifoldTransverseAt 4 α
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) y u₀ :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hEq.trans hEq_core)).mp hSign
  refine (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr ?_
  intro hEq_pt
  have hspan_pl := hTr_pl (hEq_pt.trans hEq_core)
  let φ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv_pl (discCoreMap4D F_patch u))).1
  have hcm_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F_patch) :=
    F_patch.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hu0_W : euc2ProdToEuc4 (u₀, 0) ∈ W_pl := hBox u₀ ⟨xC, trivial, rfl⟩ 0 (by simpa using hr_pos)
  have hfx_FW : discCoreMap4D F_patch x ∈ p1bStep2_planeChartMap S Φ_emb '' W_pl :=
    ⟨euc2ProdToEuc4 (u₀, 0), hu0_W, hEq_core.symm⟩
  have hφ_at : ContDiffAt ℝ ∞ φ x := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_pl ∘ discCoreMap4D F_patch) x :=
      (hinv_cd.contMDiffAt (hFWpl_o.mem_nhds hfx_FW)).comp x (hcm_cd.contMDiffAt)
    exact euc4FstCLM.contDiff.contDiffAt.comp x (contMDiffAt_iff_contDiffAt.mp h1)
  have hφ_x : φ x = u₀ := by dsimp only [φ]; rw [hEq_core, hleft _ hu0_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEv_eq : discCoreMap4D F_patch =ᶠ[𝓝 x]
      (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) ∘ φ := by
    have hO : IsOpen (OpenD2 ∩ discCoreMap4D F_patch ⁻¹' (p1bStep2_planeChartMap S Φ_emb '' W_pl)) :=
      isOpen_ball.inter (hFWpl_o.preimage hcm_cd.continuous)
    filter_upwards [hO.mem_nhds ⟨hx, hfx_FW⟩] with u hu
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu.1⟩
    let w_u : Euc2 := complexToEuc2CLE_A8 (z_patch uC)
    have hwu_W : euc2ProdToEuc4 (w_u, 0) ∈ W_pl := hBox w_u ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
    have heq_u : discCoreMap4D F_patch u = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (w_u, 0)) := by
      rw [discCoreMap4D_eq_core F_patch uC, (hz_props uC).2]
      unfold p1bStep2_planeChartMap FramedSurface.parametrization HandleSites.thickenedBase
      simp [w_u]
    have hφ_u : φ u = w_u := by dsimp only [φ]; rw [heq_u, hleft _ hwu_W, euc4ToEuc2Prod_euc2ProdToEuc4]
    change discCoreMap4D F_patch u = p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (φ u, 0))
    rw [hφ_u]; exact heq_u
  let ψ_pl : Euc2 → Euc4 := chartAt Euc4 (α y) ∘ fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))
  have hψpl_diff : DifferentiableAt ℝ ψ_pl u₀ := by
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α y)) (p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u₀, 0))) := by
      rw [← hEq_core, ← hEq_pt]
      exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hpl : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) u₀ := by
      change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (p1bStep2_planeChartMap S Φ_emb ∘ fun u => euc2ProdToEuc4 (u, 0)) u₀
      exact (hFpl_cd.contMDiffAt (hWpl_o.mem_nhds hu0_W)).comp u₀
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp u₀ hpl)).differentiableAt (by simp)
  have hfderiv_eq : fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x =
      (fderiv ℝ ψ_pl u₀).comp (fderiv ℝ φ x) := by
    have hev : (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) =ᶠ[𝓝 x] (ψ_pl ∘ φ) :=
      hEv_eq.fun_comp (chartAt Euc4 (α y))
    rw [hev.fderiv_eq, fderiv_comp x (hφ_x.symm ▸ hψpl_diff) (hφ_at.differentiableAt (by simp)), hφ_x]
  have hcore_inj : Function.Injective (fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x) := by
    let p_x : StandardHandle := (xC, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hbij_ext := hF_bij p_x
    have hpt_eq : F_patch.extMap (handleToEuc4 p_x) = α y := by rw [hEq_pt]; rfl
    rw [hpt_eq] at hbij_ext
    let ι : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    have hι_inj : Function.Injective ι := fun a b h => by
      have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 (a, 0))).1 = (euc4ToEuc2Prod (euc2ProdToEuc4 (b, 0))).1 :=
        congrArg (fun z => (euc4ToEuc2Prod z).1) h
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hF_ext_diff : DifferentiableAt ℝ (chartAt Euc4 (α y) ∘ F_patch.extMap) (handleToEuc4 p_x) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α y)) (F_patch.extMap (handleToEuc4 p_x)) := by
        rw [hpt_eq]
        exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hcomp_eq : (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) = (chartAt Euc4 (α y) ∘ F_patch.extMap) ∘ ι := by
      funext u; rfl
    rw [hcomp_eq, fderiv_comp x (show DifferentiableAt ℝ _ (ι x) from hF_ext_diff) ι.differentiableAt, ι.fderiv]
    exact hbij_ext.1.comp hι_inj
  have hφ_surj : Function.Surjective (fderiv ℝ φ x) :=
    LinearMap.injective_iff_surjective.mp fun v₁ v₂ h =>
      hcore_inj (by rw [hfderiv_eq]; exact congrArg (fderiv ℝ ψ_pl u₀) h)
  have hrng_eq : LinearMap.range (fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x).toLinearMap =
      LinearMap.range (fderiv ℝ ψ_pl u₀).toLinearMap := by
    rw [hfderiv_eq]
    ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ φ x w, rfl⟩
    · rintro ⟨w, rfl⟩; obtain ⟨w', rfl⟩ := hφ_surj w; exact ⟨w', rfl⟩
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (α y) ∘ α) y).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_patch) x).toLinearMap = ⊤
  rw [hrng_eq]; exact hspan_pl

omit [SecondCountableTopology M] in
private lemma p181_subCap_framing_apply {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32)
    (p : StandardHandle) :
    (C.subCap hα hρ0 hρ32).disc.framing p =
      C.disc.framing (p.1, ⟨WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin α + ρ * (p.2 : Euc2) 1],
        mem_closedBall_zero_iff.mpr (by
          have h1 : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
          have hp0 : |(p.2 : Euc2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hp1 : |(p.2 : Euc2) 1| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
          have hsq : ‖(WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin α + ρ * (p.2 : Euc2) 1] : Euc2)‖ ^ 2 =
              (ρ * (p.2 : Euc2) 0) ^ 2 + (Real.sin α + ρ * (p.2 : Euc2) 1) ^ 2 := by
            rw [euc2_norm_sq_expand]; simp
          have ha : |ρ * (p.2 : Euc2) 0| ≤ 1 / 32 := by
            rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((p.2 : Euc2) 0)]
          have hb : |Real.sin α + ρ * (p.2 : Euc2) 1| ≤ 3 / 32 := by
            calc |Real.sin α + ρ * (p.2 : Euc2) 1| ≤ |Real.sin α| + |ρ * (p.2 : Euc2) 1| := abs_add_le _ _
              _ = |Real.sin α| + ρ * |(p.2 : Euc2) 1| := by rw [abs_mul, abs_of_pos hρ0]
              _ ≤ 3 / 32 := by nlinarith [abs_nonneg ((p.2 : Euc2) 1)]
          nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp hb).2,
            norm_nonneg (WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin α + ρ * (p.2 : Euc2) 1] : Euc2)])⟩) := by
  rw [← (C.subCap hα hρ0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq]
  rfl

set_option maxHeartbeats 1200000 in
/-- **In-Place Normal Shrinking of a Height-2 Slot `(T_slot, D_slot)`**:
Given a height-2 slot `(T_slot, D_slot)` whose meridian framing matches `D_ext.subCap α_slot ρ_slot`,
any open neighborhood `V ⊇ range D_slot.disc.core`, and any cap `ρ_cap > 0`, returns a shrunk
height-2 slot `(T_slot', D_slot')` with `ρ' ≤ min (1/32) ρ_cap` such that `T_slot'.carrier ⊆ T_slot.carrier`,
`range D_slot'.disc.framing ⊆ range D_slot.disc.framing ∩ V`, and `D_slot'` still matches
`D_ext.subCap α_slot (ρ_slot * ρ')` verbatim! -/
theorem p1bStep3_p181_slot_shrink_into_open
    {K_obs : Set M} {b_ext b_slot : FramedDiskBoundary M K_obs}
    (D_ext : SmoothCap4D b_ext)
    {α_slot ρ_slot : ℝ} (hα_slot : |α_slot| ≤ 1 / 16) (hρ_slot0 : 0 < ρ_slot) (hρ_slot32 : ρ_slot ≤ 1 / 32)
    (T_slot : SmoothModelGrope4D b_slot 2)
    (D_slot : SmoothCap4D b_slot)
    (hDslot_inj : Function.Injective D_slot.disc.framing)
    (hDslot_fr : ∀ p : StandardHandle,
      D_slot.disc.framing p = (D_ext.subCap hα_slot hρ_slot0 hρ_slot32).disc.framing p)
    {V : Set M} (hV_open : IsOpen V) (hCore_V : Set.range D_slot.disc.core ⊆ V)
    {ρ_cap : ℝ} (hρcap0 : 0 < ρ_cap) :
    ∃ (ρ' : ℝ) (hρ'0 : 0 < ρ') (hρ'32 : ρ' ≤ 1 / 32)
      (b_slot' : FramedDiskBoundary M K_obs)
      (T_slot' : SmoothModelGrope4D b_slot' 2)
      (D_slot' : SmoothCap4D b_slot'),
      ρ' ≤ ρ_cap ∧
      T_slot'.bodyCarrier ⊆ T_slot.bodyCarrier ∧
      T_slot'.capsCarrier ⊆ T_slot.capsCarrier ∧
      T_slot'.openCapsCarrier ⊆ T_slot.openCapsCarrier ∧
      T_slot'.carrier ⊆ T_slot.carrier ∧
      Set.range D_slot'.disc.framing ⊆ Set.range D_slot.disc.framing ∩ V ∧
      D_slot'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_slot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Function.Injective D_slot'.disc.framing ∧
      (∀ p : StandardHandle,
        D_slot'.disc.framing p =
          (D_ext.subCap hα_slot (mul_pos hρ_slot0 hρ'0) (by nlinarith only [hρ_slot0, hρ_slot32, hρ'0, hρ'32])).disc.framing p) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let S0 : Set Euc4 := (fun u : ClosedD2 => handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) '' univ
  have hS0_cpt : IsCompact S0 :=
    isCompact_univ.image (contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have hS0_V : S0 ⊆ D_slot.disc.extMap ⁻¹' V := by
    rintro _ ⟨u, -, rfl⟩; rw [mem_preimage, D_slot.disc.extMap_eq]; exact hCore_V ⟨u, rfl⟩
  obtain ⟨r_v, hrv0, hrv_sub⟩ := hS0_cpt.exists_thickening_subset_open
    (hV_open.preimage D_slot.disc.contMDiff_extMap.continuous) hS0_V
  let ρ' : ℝ := min (1 / 32) (min ρ_cap (r_v / 2))
  have hρ'0 : 0 < ρ' := lt_min (by norm_num) (lt_min hρcap0 (half_pos hrv0))
  have hρ'32 : ρ' ≤ 1 / 32 := min_le_left _ _
  have hρ'_cap : ρ' ≤ ρ_cap := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'_rv : ρ' < r_v := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hrv0)
  have hα0_2 : |(0 : ℝ)| ≤ gropeShiftBound 2 := by simp [gropeShiftBound]
  have hα0_16 : |(0 : ℝ)| ≤ 1 / 16 := by norm_num
  let b_slot' := b_slot.subDisc hα0_16 hρ'0 hρ'32
  let T_slot' := (T_slot.subGrope hα0_2 hρ'0 hρ'32).1
  let D_slot' := D_slot.subCap hα0_16 hρ'0 hρ'32
  have hT_props := (T_slot.subGrope hα0_2 hρ'0 hρ'32).2
  have hD_open_inj := p181_subCap_open_and_inj D_slot hDslot_inj hα0_16 hρ'0 hρ'32
  refine ⟨ρ', hρ'0, hρ'32, b_slot', T_slot', D_slot', hρ'_cap,
    hT_props.1, hT_props.2.1, hT_props.2.2.1, union_subset_union hT_props.1 hT_props.2.1,
    subset_inter (D_slot.subCap_range_subset hα0_16 hρ'0 hρ'32) ?_,
    hD_open_inj.1, hD_open_inj.2, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [p181_subCap_framing_apply D_slot hα0_16 hρ'0 hρ'32 p, ← D_slot.disc.extMap_eq]
    refine hrv_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨p.1, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (WithLp.toLp 2 ![ρ' * (p.2 : Euc2) 0, Real.sin 0 + ρ' * (p.2 : Euc2) 1]) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hle
    have hvec : (WithLp.toLp 2 ![ρ' * (p.2 : Euc2) 0, Real.sin 0 + ρ' * (p.2 : Euc2) 1] : Euc2) = ρ' • p.2.1 := by
      ext i; fin_cases i <;> simp [Real.sin_zero]
    have hbound : ‖(WithLp.toLp 2 ![ρ' * (p.2 : Euc2) 0, Real.sin 0 + ρ' * (p.2 : Euc2) 1] : Euc2)‖ ≤ ρ' := by
      rw [hvec, norm_smul, Real.norm_of_nonneg hρ'0.le]
      exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
    change ‖euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![ρ' * (p.2 : Euc2) 0, Real.sin 0 + ρ' * (p.2 : Euc2) 1]) -
      euc2ProdToEuc4 (p.1.1, 0)‖ < r_v
    exact lt_of_le_of_lt (hle.trans hbound) hρ'_rv
  · intro p
    have h1 := p181_subCap_framing_apply D_slot hα0_16 hρ'0 hρ'32 p
    have h4 := p181_subCap_framing_apply D_ext hα_slot (mul_pos hρ_slot0 hρ'0)
      (by nlinarith only [hρ_slot0, hρ_slot32, hρ'0, hρ'32]) p
    refine h1.trans ((hDslot_fr _).trans ((p181_subCap_framing_apply D_ext hα_slot hρ_slot0 hρ_slot32 _).trans (Eq.trans ?_ h4.symm)))
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp [Real.sin_zero, mul_assoc]))

set_option maxHeartbeats 2800000 in
/-- **On-Demand Height-2 Slot → `N` Balanced `P1BStep3SurfaceDualSpheres`**:
Given ONE height-2 slot `(T_slot, D_slot)` (`D_slot.framing = (D_ext.subCap α_slot ρ_slot).framing`),
ANY closed `K_avoid` disjoint from `T_slot.carrier ∪ range D_slot.framing` (NO global `hCore_in`
hypothesis required — `F_patch` is built in a small open ball around `u_c = extMeridHitPt ... (sin α_slot)`
after shrinking `(T_slot, D_slot)` into that ball!), and ANY `N : ℕ`:
- shrinks `(T_slot, D_slot)` into `ball u_c r_c` inside `Ω_dual \ K_avoid`,
- splits `(T_slot', D_slot')` via `p1bStep3A_lemma18_2_split_height0_avoid_ZT` into `N` strictly
  pairwise-disjoint balanced dual spheres `(Δ0 r, M0 r)`,
- thins `M0 r` via `uniDual_thinCap_avoid_all_and_col` so `2/3 ≤ ‖p.1‖` avoids `T6.Φ '' r₃_surf.image`,
- builds `F_patch` via `p1bStep3_sub1E_build_flatPatch_on_collar` inside `Ω_dual \ K_avoid`,
- packages **`P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt r₃_surf T6.Φ Ω_dual K_avoid N`**! -/
theorem p1bStep3_p181_slot_split_surfaceDualSpheres
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (r₃_surf : FramedSurface) (hr₃_W : r₃_surf.image ⊆ T6.W)
    {Ω_dual K_avoid : Set M}
    (hΩ_open : IsOpen Ω_dual) (hΩ_obs : Disjoint Ω_dual OG.obstacleWExt)
    (hKavoid_cl : IsClosed K_avoid)
    {b₂' : FramedDiskBoundary M OG.obstacleWExt}
    (S₂' : SmoothModelSurfaceStage4D b₂')
    (j' : Fin S₂'.toThickened.genus)
    (S_B : SmoothModelSurfaceStage4D (S₂'.toThickened.basisB j'))
    {ε_ext α_ext ρ_ext Λ_c δ_B δ_B' ρ_tor lam_tor : ℝ}
    (hε0 : 0 < ε_ext) (hρext0 : 0 < ρ_ext) (hρext32 : ρ_ext ≤ 1 / 32)
    (hΛc0 : 0 < Λ_c) (hδB8 : δ_B ≤ 1 / 8) (hδB'4 : δ_B' ≤ δ_B / 4)
    (hlam0 : 0 < lam_tor) (hlam1 : lam_tor ≤ 1)
    {b_ext b_slot : FramedDiskBoundary M OG.obstacleWExt}
    (D_ext : SmoothCap4D b_ext)
    (hDext_R3 : ∀ y ∈ Set.range D_ext.disc.framing, y ∈ T6.Φ '' r₃_surf.image → y ∈ S_B.toThickened.coreSurface)
    (hDext_formula : ∀ p : StandardHandle,
      D_ext.disc.framing p = S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (handleToEuc4 p))))
    (hDext_hits : ∀ s : ℝ, (hs : |s| ≤ 1 / 8) →
      let u_hit : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], mem_closedBall_zero_iff.mpr (p181_norm_zero_s_le_one hs)⟩
      1 - δ_B' < ‖u_hit‖ ∧ ‖u_hit‖ < 1 ∧
      D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
        S_B.baseMap (euc2ProdToEuc4 (u_hit, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
        D_ext.disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_hit, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_hit)
    (hSB_collar_r3 : ∀ u : Euc2, (hu_lo : 1 - δ_B / 4 ≤ ‖u‖) → ‖u‖ ≤ 1 →
      have hu_pos : 0 < ‖u‖ := by linarith only [hu_lo, hδB8]
      have hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      z_u ∈ r₃_surf.sites.puncturedDisk ∧
      (‖u‖ < 1 → z_u ∈ ball (0 : ℂ) 1 ∩ r₃_surf.sites.remainingPlane (closedDisk 2)) ∧
      S_B.baseMap (euc2ProdToEuc4 (u, 0)) =
        T6.Φ (r₃_surf.parametrization (r₃_surf.sites.planeInclusion z_u)))
    (huInv_open : ∀ U : Set Euc2, IsOpen U → (∀ u ∈ U, 1 - δ_B / 4 < ‖u‖ ∧ ‖u‖ < 1) →
      IsOpen ((fun u : Euc2 =>
        if hu : ‖u‖ = 0 then (0 : ℂ) else
        let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)),
            inv_mul_cancel₀ hu]
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
          (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
            ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val) '' U))
    (hOff_core : ∀ (u_p v_p : Euc2), 1 - δ_B' < ‖u_p‖ → ‖u_p‖ < 1 → ‖v_p‖ ≤ 1 → v_p ≠ 0 →
      S_B.baseMap (euc2ProdToEuc4 (u_p, v_p)) ∉ T6.Φ '' r₃_surf.image)
    {α_slot ρ_slot : ℝ} (hα_slot : |α_slot| ≤ 1 / 16) (hρ_slot0 : 0 < ρ_slot) (hρ_slot32 : ρ_slot ≤ 1 / 32)
    (T_slot : SmoothModelGrope4D b_slot 2)
    (D_slot : SmoothCap4D b_slot)
    (hDslot_inj : Function.Injective D_slot.disc.framing)
    (hDslot_rng_ext : Set.range D_slot.disc.framing ⊆ Set.range D_ext.disc.framing)
    (hDslot_fr : ∀ p : StandardHandle,
      D_slot.disc.framing p = (D_ext.subCap hα_slot hρ_slot0 hρ_slot32).disc.framing p)
    (hDslot_open_disj_T : Disjoint (D_slot.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T_slot.carrier)
    (hTslot_open_disj_D : Disjoint T_slot.openCapsCarrier (Set.range D_slot.disc.framing))
    (hTslot_UZ : T_slot.carrier ⊆ Ω_dual \ (K_avoid ∪ T6.Φ '' r₃_surf.image))
    (hDslot_UZ : Set.range D_slot.disc.framing ⊆ Ω_dual \ K_avoid)
    (N : ℕ) :
    Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt r₃_surf T6.Φ Ω_dual K_avoid N) := by
  classical
  have hr3_cl : IsClosed (T6.Φ '' r₃_surf.image) :=
    (r₃_surf.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hr₃_W)).isClosed
  -- Step 1: Center `u_c := extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin α_slot)` and carve `r_c > 0` inside `Ω_dual \ K_avoid`!
  have hs0_le : |Real.sin α_slot| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans hα_slot).trans (by norm_num)
  let u_c : Euc2 := extMeridHitPt ε_ext Λ_c ρ_ext (Real.sin α_slot)
  have huc_hit := hDext_hits (Real.sin α_slot) hs0_le
  have huc_in_Ω : S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) ∈ Ω_dual \ K_avoid := by
    have hEq : S_B.baseMap (euc2ProdToEuc4 (u_c, 0)) = D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      change _ = D_slot.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hDslot_fr, p181_subCap_framing_apply D_ext hα_slot hρ_slot0 hρ_slot32]
      convert huc_hit.2.2.1.symm using 2
      exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp))
    rw [hEq]; exact hDslot_UZ (D_slot.disc.range_core_subset (mem_range_self _))
  have hAnn_open : IsOpen {u : Euc2 | 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAnn_dom : ∀ u : Euc2, 1 - δ_B' < ‖u‖ → ‖u‖ < 1 → euc2ProdToEuc4 (u, 0) ∈ S_B.baseOpenDom := by
    intro u hlo hhi
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hhi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact S_B.base_subset_dom ⟨p_u, fun l => by
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
      linarith, rfl⟩
  let U_patch_dom : Set Euc2 :=
    {u : Euc2 | 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1} ∩
      (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ⁻¹' (Ω_dual \ K_avoid)
  have hUpatch_o : IsOpen U_patch_dom := by
    have hcont : ContinuousOn (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0)))
        {u : Euc2 | 1 - δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
      S_B.contMDiffOn_baseMap.continuousOn.comp
        (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun u hu => hAnn_dom u hu.1 hu.2)
    exact hcont.isOpen_inter_preimage hAnn_open (hΩ_open.sdiff hKavoid_cl)
  obtain ⟨r_open, hropen0, hropen_sub⟩ := Metric.isOpen_iff.mp hUpatch_o u_c ⟨⟨huc_hit.1, huc_hit.2.1⟩, huc_in_Ω⟩
  let r_c : ℝ := r_open / 3
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_sub : closedBall u_c (2 * r_c) ⊆ U_patch_dom :=
    (closedBall_subset_ball (by dsimp [r_c]; linarith)).trans hropen_sub
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_sub hu).1.1; linarith
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_sub hu).1.2
  -- Step 2: Shrink `(T_slot, D_slot)` so ALL `N` split hits land inside `ball u_c r_c`!
  let ρ_cap : ℝ := r_c / (ε_ext / Λ_c + 1)
  have hρcap0 : 0 < ρ_cap := div_pos hrc0 (by positivity)
  obtain ⟨ρ', hρ'0, hρ'32, b_slot', T_slot', D_slot', hρ'_cap, _, _, hTs'_open, hTs'_car,
      hDs'_rng, hDs'_open, hDs'_inj, hDs'_fr⟩ :=
    p1bStep3_p181_slot_shrink_into_open D_ext hα_slot hρ_slot0 hρ_slot32 T_slot D_slot
      hDslot_inj hDslot_fr isOpen_univ (subset_univ _) hρcap0
  let ρ_eff : ℝ := ρ_slot * ρ'
  have hρeff0 : 0 < ρ_eff := mul_pos hρ_slot0 hρ'0
  have hρeff32 : ρ_eff ≤ 1 / 32 := by dsimp [ρ_eff]; nlinarith only [hρ_slot0, hρ_slot32, hρ'0, hρ'32]
  -- Step 3: Split `(T_slot', D_slot')` via Lemma 18.2 into `N` balanced height-0 dual spheres!
  obtain ⟨α_sp, ρ_sp, hα_sp, hρsp0, hρsp32, Δ0, M0_raw, hΔ_UZ, hM_UZ, hM_inj, hM_core,
      hΔ_open_M, hSp_pw, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3A_lemma18_2_split_height0_avoid_ZT P.orient T_slot' D_slot' hDs'_inj
      (hDslot_open_disj_T.mono hDs'_open hTs'_car)
      (hTslot_open_disj_D.mono hTs'_open (hDs'_rng.trans inter_subset_left))
      Ω_dual hΩ_open hΩ_obs K_avoid hKavoid_cl (T6.Φ '' r₃_surf.image) hr3_cl
      (hTs'_car.trans hTslot_UZ) ((hDs'_rng.trans inter_subset_left).trans hDslot_UZ) N
  let s_val (q : Fin N) : ℝ := Real.sin α_slot + ρ_eff * Real.sin (α_sp q)
  have hs_le : ∀ q : Fin N, |s_val q| ≤ 1 / 8 := fun q => by
    have h1 : |Real.sin α_slot| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα_slot
    have h2 : |Real.sin (α_sp q)| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (hα_sp q)
    calc |s_val q| ≤ |Real.sin α_slot| + |ρ_eff * Real.sin (α_sp q)| := abs_add_le _ _
      _ = |Real.sin α_slot| + ρ_eff * |Real.sin (α_sp q)| := by rw [abs_mul, abs_of_pos hρeff0]
      _ ≤ 1 / 8 := by nlinarith only [h1, h2, hρeff0, hρeff32, abs_nonneg (Real.sin (α_sp q))]
  have hMraw_core_eq : ∀ (q : Fin N) (u : ClosedD2),
      (M0_raw q).disc.core u = D_ext.disc.framing (u, ⟨WithLp.toLp 2 ![0, s_val q],
        mem_closedBall_zero_iff.mpr (p181_norm_zero_s_le_one (hs_le q))⟩) := fun q u => by
    rw [hM_core q u]
    change (D_slot'.subCap (hα_sp q) hρsp0 hρsp32).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [p181_subCap_framing_apply D_slot' (hα_sp q) hρsp0 hρsp32, hDs'_fr,
      p181_subCap_framing_apply D_ext hα_slot hρeff0 hρeff32]
    congr 1; exact Prod.ext rfl (Subtype.ext (by ext i; fin_cases i <;> simp [s_val]))
  have hMraw_S_only : ∀ (q : Fin N) (w : ClosedD2),
      (M0_raw q).disc.core w ∈ T6.Φ '' r₃_surf.image → (w : Euc2) = 0 := fun q w hw => by
    have hD_mem : (M0_raw q).disc.core w ∈ Set.range D_ext.disc.framing :=
      hDslot_rng_ext ((hDs'_rng.trans inter_subset_left)
        ((hM_UZ q ((M0_raw q).disc.range_core_subset (mem_range_self w))).1))
    have hSB_mem : (M0_raw q).disc.core w ∈ S_B.toThickened.coreSurface := hDext_R3 _ hD_mem hw
    have hHit := (hDext_hits (s_val q) (hs_le q)).2.2.2.1 w ((M0_raw q).disc.core w) hSB_mem (hMraw_core_eq q w).symm
    exact congrArg Subtype.val hHit.1
  -- Step 4: Thin `M0_raw q` so `{2 / 3 ≤ ‖p.1‖}` avoids `T6.Φ '' r₃_surf.image`!
  have hM0_ex : ∀ q : Fin N, ∃ M0 : SmoothCap4D (b_slot'.subDisc (hα_sp q) hρsp0 hρsp32),
      Function.Injective M0.disc.framing ∧
      Set.range M0.disc.framing ⊆ Set.range (M0_raw q).disc.framing ∧
      M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (M0_raw q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, M0.disc.core u = (M0_raw q).disc.core u) ∧
      Disjoint (M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (T6.Φ '' r₃_surf.image) := fun q => by
    obtain ⟨M0, hInj, hRng, hOpen, hCore, _, _, hCol⟩ :=
      uniDual_thinCap_avoid_all_and_col (M0_raw q) (hM_inj q) isClosed_empty hr3_cl
        (fun _ => id) (disjoint_empty _)
        (fun u hu23 hr3 => by have h0 := hMraw_S_only q u hr3; rw [h0, norm_zero] at hu23; linarith)
        (Set.disjoint_left.mpr (by
          rintro _ ⟨p, rfl⟩ hr3
          exact (hΔ_UZ q ⟨p.1, (Δ0 q).disc.agrees_boundary p⟩).2 (Or.inr hr3)))
    exact ⟨M0, hInj, hRng, hOpen, hCore, hCol⟩
  choose M0 hM0_inj hM0_rng hM0_open hM0_core hM0_col_disj using hM0_ex
  let K_pkg (q : Fin N) : Set M := Set.range (Δ0 q).disc.framing ∪ Set.range (M0 q).disc.framing
  have hKpkg_cpt : ∀ q, IsCompact (K_pkg q) := fun q =>
    (isCompact_range (Δ0 q).disc.framing.continuous).union (isCompact_range (M0 q).disc.framing.continuous)
  have hKpkg_pw : Pairwise (fun q₁ q₂ : Fin N => Disjoint (K_pkg q₁) (K_pkg q₂)) := fun q₁ q₂ hne =>
    (hSp_pw hne).mono (union_subset_union Subset.rfl (hM0_rng q₁)) (union_subset_union Subset.rfl (hM0_rng q₂))
  obtain ⟨O_q, hOq_o, hKpkg_Oq, hOq_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds K_pkg hKpkg_cpt hKpkg_pw (locallyFinite_of_finite _)
  let V_seam (q : Fin N) : Set M := O_q q ∩ (Ω_dual \ (K_avoid ∪ T6.Φ '' r₃_surf.image))
  have hVseam_o : ∀ q, IsOpen (V_seam q) := fun q => (hOq_o q).inter (hΩ_open.sdiff (hKavoid_cl.union hr3_cl))
  -- Step 5: Build embedded flat patch `F_patch` on `closedBall u_c (2 * r_c)` inside `Ω_dual \ K_avoid`!
  obtain ⟨b_F, F_patch, τ_F, hτF0, hτF4, hF_inj, hF_bij, hF_rng_sub, hF_fr, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar S_B hrc0 hBall_lo hBall_hi
      Ω_dual hΩ_open hΩ_obs K_avoid hKavoid_cl (fun u hu => (hBall_sub hu).2)
  let zOf : Euc2 → ℂ := fun u =>
    if hu : ‖u‖ = 0 then 0 else
    let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hu)), inv_mul_cancel₀ hu]
    (1 - ρ_tor * (1 + Λ_c * (1 - ‖u‖))) •
      (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
  let z_patch : ClosedD2 → ℂ := fun x => zOf (u_c + r_c • x.1)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith only [mem_closedBall_zero_iff.mp x.2, hrc0]
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃_surf.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ (r₃_surf.parametrization (r₃_surf.sites.planeInclusion (z_patch x))) := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := (hBall_sub (hu_in_ball x)).1
    have hu_ne : ‖u_c + r_c • x.1‖ ≠ 0 := by linarith
    have hcol := hSB_collar_r3 (u_c + r_c • x.1) (by linarith) hu_hi.le
    have hzp_eq : z_patch x = (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ hu_ne])⟩)).val := by
      dsimp only [z_patch, zOf]; rw [dite_eq_right hu_ne]
    rw [hzp_eq, hF_core x]
    exact ⟨hcol.2.1 hu_hi, hcol.2.2⟩
  have hz_cont : Continuous z_patch := by
    have hsub_ne : ∀ x : ClosedD2, ‖u_c + r_c • x.1‖ ≠ 0 := fun x => by linarith [hBall_lo _ (hu_in_ball x)]
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add (continuous_subtype_val.const_smul r_c)
    have hdir_c : Continuous (fun x : ClosedD2 =>
        (⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
            inv_mul_cancel₀ (hsub_ne x)])⟩ : BoundaryS1)) :=
      ((haff.norm.inv₀ hsub_ne).smul haff).subtype_mk _
    have hEq : z_patch = fun x : ClosedD2 =>
        (1 - ρ_tor * (1 + Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
        (p1bStep3_pinchBridgeCircle lam_tor (unitCircleEquivBoundaryS1_A9.symm
          ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [hBall_lo _ (hu_in_ball x)]),
              inv_mul_cancel₀ (hsub_ne x)])⟩)).val := by
      funext x; dsimp only [z_patch, zOf]; rw [dite_eq_right (hsub_ne x)]
    rw [hEq]
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous hlam0 hlam1).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have h1 : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    have h2 : (x₁, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      hF_inj h1
    exact (Prod.mk.inj h2).1
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    have hEq : z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} = zOf '' ball u_c r_c := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨u_c + r_c • x.1, by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
          nlinarith only [mem_ball_zero_iff.mp hx, hrc0], rfl⟩
      · rintro ⟨u, hu, rfl⟩
        let x : Euc2 := r_c⁻¹ • (u - u_c)
        have hx1 : ‖x‖ < 1 := by
          dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc0.le)]
          rw [inv_mul_lt_iff₀ hrc0, mul_one]; exact mem_ball.mp hu
        refine ⟨⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩, mem_ball_zero_iff.mpr hx1, ?_⟩
        dsimp only [z_patch, x]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
    rw [hEq]
    exact huInv_open (ball u_c r_c) isOpen_ball fun u hu => by
      have hm : u ∈ closedBall u_c (2 * r_c) := by
        rw [mem_closedBall]; exact (mem_ball.mp hu).le.trans (by linarith)
      exact ⟨by linarith [(hBall_sub hm).1.1], (hBall_sub hm).1.2⟩
  have hF_off_core_disj_S : Disjoint (Set.range F_patch.framing \ Set.range F_patch.core) (T6.Φ '' r₃_surf.image) := by
    rw [Set.disjoint_left]; rintro y ⟨⟨p, rfl⟩, hncore⟩ hr3
    have hp2_ne : p.2.1 ≠ 0 := fun h0 => hncore ⟨p.1, by
      change F_patch.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext h0.symm)⟩
    rw [hF_fr p] at hr3
    have hup_bd := (hBall_sub (hu_in_ball p.1)).1
    have hvp_le : ‖τ_F • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hτF0.le]
      nlinarith only [mem_closedBall_zero_iff.mp p.2.2, hτF0, hτF4]
    exact hOff_core (u_c + r_c • p.1.1) (τ_F • p.2.1) hup_bd.1 hup_bd.2 hvp_le (smul_ne_zero hτF0.ne' hp2_ne) hr3
  -- Step 6: Compute `x_end q` and package `P1BStep3SurfaceDualSpheres`!
  let x_end : Fin N → Euc2 := fun q => r_c⁻¹ • (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q) - u_c)
  have hxend_open : ∀ q : Fin N, x_end q ∈ OpenD2 := fun q => by
    have hdiff : extMeridHitPt ε_ext Λ_c ρ_ext (s_val q) - u_c =
        ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * (ρ_eff * Real.sin (α_sp q)))) • torusAntiE0 := by
      dsimp only [extMeridHitPt, extMeridHitRadius, u_c, s_val]; rw [← sub_smul]; congr 1; ring
    rw [mem_ball_zero_iff]; dsimp only [x_end]
    rw [hdiff, smul_smul, norm_smul, norm_torusAntiE0, mul_one, Real.norm_eq_abs]
    have hεΛ_lt : (ε_ext / Λ_c) / (ε_ext / Λ_c + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hρeff_le : ρ_eff ≤ (1 / 32) * (r_c / (ε_ext / Λ_c + 1)) := by
      dsimp only [ρ_eff, ρ_cap] at hρ'_cap ⊢; nlinarith only [hρ_slot0, hρ_slot32, hρ'0, hρ'_cap]
    have hsin_le : |Real.sin (α_sp q)| ≤ 1 / 16 := Real.abs_sin_le_abs.trans (hα_sp q)
    have hcalc : |r_c⁻¹ * ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * (ρ_eff * Real.sin (α_sp q))))| =
        r_c⁻¹ * ((ε_ext / Λ_c) * ((1 / 4 : ℝ) * ρ_ext * ρ_eff * |Real.sin (α_sp q)|)) := by
      have hpos : 0 < r_c⁻¹ * ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * ρ_eff)) := by positivity
      rw [show r_c⁻¹ * ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * (ρ_eff * Real.sin (α_sp q)))) =
        (r_c⁻¹ * ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext * ρ_eff))) * Real.sin (α_sp q) by ring,
        abs_mul, abs_of_pos hpos]; ring
    rw [hcalc]
    have hprod_le : r_c⁻¹ * ((ε_ext / Λ_c) * ρ_eff) ≤ 1 / 32 := by
      have h1 : r_c⁻¹ * ((ε_ext / Λ_c) * ρ_eff) ≤ r_c⁻¹ * ((ε_ext / Λ_c) * ((1 / 32) * (r_c / (ε_ext / Λ_c + 1)))) := by
        have hpos : 0 ≤ r_c⁻¹ * (ε_ext / Λ_c) := by positivity
        nlinarith only [hpos, hρeff_le]
      have h2 : r_c⁻¹ * ((ε_ext / Λ_c) * ((1 / 32) * (r_c / (ε_ext / Λ_c + 1)))) =
          (1 / 32) * ((ε_ext / Λ_c) / (ε_ext / Λ_c + 1)) := by
        field_simp [hrc0.ne', hΛc0.ne', (show (0 : ℝ) < ε_ext / Λ_c + 1 by positivity).ne']
      linarith
    have hrem_le : (1 / 4 : ℝ) * ρ_ext * |Real.sin (α_sp q)| ≤ 1 := by
      nlinarith only [hρext0, hρext32, hsin_le, abs_nonneg (Real.sin (α_sp q))]
    have hprod_nonneg : 0 ≤ r_c⁻¹ * ((ε_ext / Λ_c) * ρ_eff) := by positivity
    have hrew : r_c⁻¹ * ((ε_ext / Λ_c) * ((1 / 4 : ℝ) * ρ_ext * ρ_eff * |Real.sin (α_sp q)|)) =
        (r_c⁻¹ * ((ε_ext / Λ_c) * ρ_eff)) * ((1 / 4 : ℝ) * ρ_ext * |Real.sin (α_sp q)|) := by ring
    rw [hrew]; nlinarith only [hprod_le, hprod_nonneg, hrem_le, hρext0, abs_nonneg (Real.sin (α_sp q))]
  have hxend_eq_uh : ∀ q : Fin N, u_c + r_c • x_end q = extMeridHitPt ε_ext Λ_c ρ_ext (s_val q) := fun q => by
    dsimp only [x_end]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
  have hxend_inj : Function.Injective x_end := fun q₁ q₂ hEq => by
    by_contra hne
    have h1 : extMeridHitPt ε_ext Λ_c ρ_ext (s_val q₁) = extMeridHitPt ε_ext Λ_c ρ_ext (s_val q₂) := by
      rw [← hxend_eq_uh q₁, ← hxend_eq_uh q₂, hEq]
    have h2 := congrArg (fun v : Euc2 => v 0) h1
    simp only [extMeridHitPt, extMeridHitRadius, PiLp.smul_apply, smul_eq_mul, torusAntiE0, Matrix.cons_val_zero, mul_neg, mul_one] at h2
    have hs_eq : s_val q₁ = s_val q₂ := by
      have hcoef : (ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext) ≠ 0 := by positivity
      have hsub : ((ε_ext / (2 * Λ_c)) * ((1 / 2 : ℝ) * ρ_ext)) * (s_val q₁ - s_val q₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp hsub).resolve_left hcoef]
    have hpt : (M0_raw q₁).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (M0_raw q₂).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hMraw_core_eq q₁, hMraw_core_eq q₂]; simp only [hs_eq]
    exact Set.disjoint_left.mp (hSp_pw hne)
      (Or.inr ((M0_raw q₁).disc.range_core_subset ⟨_, rfl⟩))
      (Or.inr ((M0_raw q₂).disc.range_core_subset ⟨_, hpt.symm⟩))
  refine ⟨{
    b_F := b_F
    F_patch := F_patch
    z_patch := z_patch
    b_m := fun q => b_slot'.subDisc (hα_sp q) hρsp0 hρsp32
    Δ0 := Δ0
    M0 := M0
    V_seam := V_seam
    x_end := x_end
    F_inj := hF_inj
    F_bij := hF_bij
    F_range_sub := hF_rng_sub
    F_off_core_disj_S := hF_off_core_disj_S
    z_cont := hz_cont
    z_inj := hz_inj
    z_open_img := hz_open_img
    z_props := hz_props
    F_transv_of_plane := p181_F_transv_of_plane P.orient F_patch hF_bij r₃_surf
      T6.openW T6.smooth T6.injective T6.regular hr₃_W z_patch hz_cont hz_props
    sp_sub := fun q => union_subset (union_subset
      (fun y hy => ⟨(hΔ_UZ q hy).1, fun hK => (hΔ_UZ q hy).2 (Or.inl hK)⟩)
      (fun y hy => (hM_UZ q (hM0_rng q hy)).2))
      (fun y hy => ⟨hy.2.1, fun hK => hy.2.2 (Or.inl hK)⟩)
    V_seam_props := fun q => ⟨hVseam_o q, fun y hy => by
      have hΔ : y ∈ Set.range (Δ0 q).disc.framing := by rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (Δ0 q).disc.agrees_boundary p⟩
      exact ⟨hKpkg_Oq q (Or.inl hΔ), (hΔ_UZ q hΔ).1, (hΔ_UZ q hΔ).2⟩,
      hΩ_obs.mono_left (inter_subset_right.trans sdiff_subset)⟩
    sp_pw := fun q₁ q₂ hne => (hOq_pw hne).mono
      (union_subset (hKpkg_Oq q₁) inter_subset_left) (union_subset (hKpkg_Oq q₂) inter_subset_left)
    M0_inj := hM0_inj
    Δ_open_disj_M := fun q => (hΔ_open_M q).mono_right (hM0_open q)
    Δ_sign := hΔ_sign
    Δ_fin := hΔ_fin
    Δ_nt := hΔ_nt
    Δ_bal := hΔ_bal
    Δ_V_disj_S := fun q => Disjoint.union_left
      (Set.disjoint_left.mpr fun _ hy hr3 => (hΔ_UZ q hy).2 (Or.inr hr3))
      (Set.disjoint_left.mpr fun _ hy hr3 => hy.2.2 (Or.inr hr3))
    M_col_disj_S := hM0_col_disj
    M_core_S_only := fun q w hw => hMraw_S_only q w (hM0_core q w ▸ hw)
    x_end_inj := hxend_inj
    x_end_open := hxend_open
    M_hit_eq := fun q => by
      rw [discCoreMap4D_eq_core (M0 q).disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core q,
        hMraw_core_eq q, (hDext_hits (s_val q) (hs_le q)).2.2.1,
        hF_cm (x_end q) ((mem_ball_zero_iff.mp (hxend_open q)).trans (by norm_num)), hxend_eq_uh q]
    M_hit_transv := fun q => by
      have hEq_hit : discCoreMap4D F_patch (x_end q) = discCoreMap4D (M0 q).disc 0 := by
        rw [discCoreMap4D_eq_core (M0 q).disc ⟨0, mem_closedBall_self zero_le_one⟩, hM0_core q,
          hMraw_core_eq q, (hDext_hits (s_val q) (hs_le q)).2.2.1,
          hF_cm (x_end q) ((mem_ball_zero_iff.mp (hxend_open q)).trans (by norm_num)), hxend_eq_uh q]
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_hit).mpr ?_
      intro _
      have htr := (hDext_hits (s_val q) (hs_le q)).2.2.2.2
      have hHit_eq_M : S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
          (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s_val q])))) =
          S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q), 0)) := by
        have hf := hDext_formula (⟨0, mem_closedBall_self zero_le_one⟩,
          ⟨WithLp.toLp 2 ![0, s_val q], mem_closedBall_zero_iff.mpr (p181_norm_zero_s_le_one (hs_le q))⟩)
        dsimp only [handleToEuc4] at hf
        rw [← hf]
        exact (hDext_hits (s_val q) (hs_le q)).2.2.1
      have hspan := htr hHit_eq_M
      have hEvM : discCoreMap4D (M0 q).disc =ᶠ[𝓝 (0 : Euc2)]
          fun x : Euc2 => S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s_val q])))) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with x hx
        let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
        rw [discCoreMap4D_eq_core (M0 q).disc xC, hM0_core q xC, hMraw_core_eq q xC, hDext_formula]; rfl
      let g_aff : Euc2 → Euc2 := fun u => u_c + r_c • u
      have hEvF : discCoreMap4D F_patch =ᶠ[𝓝 (x_end q)] (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          ((mem_ball_zero_iff.mp (hxend_open q)).trans (by norm_num : (1 : ℝ) < 6 / 5))] with u hu
        exact hF_cm u hu
      have hpt_eq : discCoreMap4D F_patch (x_end q) =
          S₂'.torusMap j' (extLinkingAnnulus4D ε_ext α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, s_val q])))) := by
        rw [hEq_hit, hEvM.self_of_nhds]
      have hF_fd : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) (x_end q)).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q))).toLinearMap := by
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (discCoreMap4D F_patch (x_end q)))
            (S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q), 0))) := by
          rw [← hHit_eq_M, ← hpt_eq]
          exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        have hSB_dom : euc2ProdToEuc4 (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q), 0) ∈ S_B.baseOpenDom := by
          have hb := (hBall_sub (hxend_eq_uh q ▸ hu_in_ball ⟨x_end q, ball_subset_closedBall (hxend_open q)⟩)).1
          exact hAnn_dom _ hb.1 hb.2
        have hSB_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0)))
            (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q)) := by
          change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (S_B.baseMap ∘ fun u => euc2ProdToEuc4 (u, 0)) _
          exact (S_B.contMDiffOn_baseMap.contMDiffAt (S_B.isOpen_baseOpenDom.mem_nhds hSB_dom)).comp
            (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q))
            (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        have hdiff_SB : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q)) :=
          (contMDiffAt_iff_contDiffAt.mp (hch.comp (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q)) hSB_at)).differentiableAt (by simp)
        have hg_der : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) (x_end q) := by
          have h1 : HasFDerivAt (fun u : Euc2 => u_c + r_c • u) (0 + r_c • ContinuousLinearMap.id ℝ Euc2) (x_end q) :=
            (hasFDerivAt_const u_c (x_end q)).add ((hasFDerivAt_id (x_end q)).const_smul r_c)
          simpa only [zero_add] using h1
        have hcomp_eq : (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) =ᶠ[𝓝 (x_end q)]
            (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) ∘ g_aff :=
          hEvF.fun_comp _
        rw [hcomp_eq.fderiv_eq, fderiv_comp (x_end q) (by dsimp only [g_aff]; rw [hxend_eq_uh q]; exact hdiff_SB) hg_der.differentiableAt,
          hg_der.fderiv]
        dsimp only [g_aff]; rw [hxend_eq_uh q]
        ext v; constructor
        · rintro ⟨w, rfl⟩; exact ⟨r_c • w, rfl⟩
        · rintro ⟨w, rfl⟩
          refine ⟨r_c⁻¹ • w, ?_⟩
          change (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘
            fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (extMeridHitPt ε_ext Λ_c ρ_ext (s_val q)))
            ((r_c • ContinuousLinearMap.id ℝ Euc2) (r_c⁻¹ • w)) = _
          simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul]
          rfl
      have hM_fd : fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D (M0 q).disc) 0 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ fun x => S₂'.torusMap j'
            (extLinkingAnnulus4D ε_ext α_ext ρ_ext (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s_val q]))))) 0 :=
        (hEvM.fun_comp _).fderiv_eq
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D F_patch) (x_end q)).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D F_patch (x_end q)) ∘ discCoreMap4D (M0 q).disc) 0).toLinearMap = ⊤
      rw [hF_fd, hM_fd, hpt_eq, sup_comm]
      exact hspan
    M_hit_uniq := fun q w u hEq => by
      have hFu_core : F_patch.core u ∈ S_B.toThickened.coreSurface := by
        rw [hF_core u, S_B.coreSurface_eq]; left
        have hb := (hBall_sub (hu_in_ball u)).1
        let p_u : StandardHandle := (⟨u_c + r_c • u.1, mem_closedBall_zero_iff.mpr hb.2.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨handleToEuc4 p_u, ⟨p_u, ⟨fun l => by
          by_contra hlt; push Not at hlt
          have hq := punctureBall_norm_lt_quarter S_B.genus_pos l hlt.le
          change ‖u_c + r_c • u.1‖ < 1 / 4 at hq
          linarith [hb.1, hδB8, hδB'4], rfl⟩, rfl⟩, rfl⟩
      rw [hM0_core q w, hMraw_core_eq q w] at hEq
      have hHit := (hDext_hits (s_val q) (hs_le q)).2.2.2.1 w (F_patch.core u) hFu_core hEq
      refine ⟨congrArg Subtype.val hHit.1, ?_⟩
      have hFu_eq : F_patch.core u = F_patch.core ⟨x_end q, ball_subset_closedBall (hxend_open q)⟩ := by
        rw [hHit.2, hF_core ⟨x_end q, ball_subset_closedBall (hxend_open q)⟩, hxend_eq_uh q]
      have hpair := hF_inj hFu_eq
      exact congrArg Subtype.val (Prod.mk.inj hpair).1
  }⟩

end OnDemandSlotSplit

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_height2_capsCarrier_disj_bdy
#print axioms Poincare4DModern.Core.p1bStep3_p181_restore_subDisc0_collar_germ
#print axioms Poincare4DModern.Core.p1bStep3_p181_split_Text_height2_push_Gkeep_and_contract_Fplus
#print axioms Poincare4DModern.Core.p1bStep3_p181_slot_shrink_into_open
#print axioms Poincare4DModern.Core.p1bStep3_p181_slot_split_surfaceDualSpheres