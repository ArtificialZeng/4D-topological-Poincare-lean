import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unified 3-Pass Enumeration Driver Core
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_01_GenPosAndHopHelpers4D`)

Engine-independent, zero-hop-blowup countable locally-finite 3-pass separation driver for the
unified Mode-I `P1B-3A` pipeline (`≤ 2 → 6 → 14 → 42 ≤ 47` hops):

1. **Transversality & Hop-Budget Helpers**:
   - Local-germ preservation of `IsManifoldTransverseAt 4` and `manifoldTransverseSign4D ≠ 0`.
   - `p1bStep3_cap7_gp_hop2`: every Stage-0 general-position cap `S0.cap7_gp` has hop radius `≤ 2`.
   - `p1bStep3_hopJump_update`: proves `range C'.core ⊆ range C.core ∪ Ω_hop l r_tgt` preserves
     `r_src + 2 * r_tgt` hop radius with **zero sequential blowup** across multiple targets.
   - `p1bStep3_lf_inter_compact`, `p1bStep3_terminal_core_disj_other_bdy`.
2. **Global General-Position Family & Single-Cap Replacement Invariance**:
   - `P1BStep3GlobalCapFamily`: full terminal-indexed family of `SwarmLevel4OutletDisk`s on `C1.T6`
     with `open_own`, `foreign_base`, `obs_clear`, per-index hop bound `≤ M_rad` (`2 * M_rad ≤ 99`),
     and global `(transv, fin_dp, no_triple)`.
   - `P1BStep3ClearPairResult`: minimal exact postcondition of clearing one source cap `a` off one
     target cap `b ≠ a` while protecting `K_prot = ⋃ c ≠ a, c ≠ b, core c` and `X_keep = core a ∩ K_prot`.
   - `p1bStep3_capFamily_replace_single`: preserves ALL `P1BStep3GlobalCapFamily` invariants,
     clears `(a, b)`, and preserves exact intersection sets `core a ∩ core c` for all `c ≠ a, b`.
3. **Abstract Single-Pass & 3-Pass Drivers**:
   - `p1bStep3_unified_singlePass`: ONE unified countable `Nat.rec` + inner `Finset.induction` driver
     handling BOTH self-separation (`isSrc = isTgt`, Passes 1 & 3) AND cross-separation
     (`Disjoint isSrc isTgt`, Pass 2), with immediate step-`enum a + 1` stabilization and zero hop blowup!
   - `p1bStep3_unified_threePass_of_clearStep`: executes Pass 1 (`2 → 6`), Pass 2 (`2 + 6 + 6 = 14`),
     and Pass 3 (`14 → 42 ≤ 47`) from `S0.cap7_gp` and invokes compiled
     `p1bStep3_separatedCores_of_hopRad (m_rad := 42)`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Local-Germ Transversality & Compact Local-Finiteness Helpers -/

section TransvAndLFHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds
    (orient : SmoothOrientation4D M) {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  rw [hα.eq_of_nhds]
  unfold transverseSign transverseDiffMap
  dsimp only
  rw [(hα.fun_comp _).fderiv_eq, (hβ.fun_comp _).fderiv_eq]

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep3_sub1BC_isManifoldTransverseAt_congr_nhds
    {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂)
    (htr : IsManifoldTransverseAt 4 α₁ β₁ x y) :
    IsManifoldTransverseAt 4 α₂ β₂ x y := by
  intro hEq
  have hEq1 : α₁ x = β₁ y := by rw [hα.eq_of_nhds, hβ.eq_of_nhds]; exact hEq
  have h1 := htr hEq1
  dsimp only at h1 ⊢
  rw [← hα.eq_of_nhds, ← (hα.fun_comp _).fderiv_eq, ← (hβ.fun_comp _).fderiv_eq]
  exact h1

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep3_sub1BC_lf_inter_compact {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (f i ∩ C).Nonempty}.Finite := by
  have hopen : ∀ x ∈ C, IsOpen (interior (hlf x).choose) := fun _ _ => isOpen_interior
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hC.elim_finite_subcover_image hopen (fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, mem_interior_iff_mem_nhds.mpr (hlf x).choose_spec.1⟩)
  refine (ht_fin.biUnion fun x _ => (hlf x).choose_spec.2).subset ?_
  rintro i ⟨y, hyf, hyC⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht_cov hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨y, hyf, interior_subset hyU⟩⟩

end TransvAndLFHelpers

/-! ## Section 2 — Hop-Budget, Boundary-Circle & Global General-Position Family -/

section GlobalCapFamily

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Anchor point `(C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt` on tower `k`. -/
def p1bStep3_t6Anchor (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k : OG.κ) : M :=
  (C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt

/-- Open `m`-hop ball around `p1bStep3_t6Anchor C1 k`. -/
def p1bStep3_hopRoom (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (k : OG.κ) (m : ℕ) : Set M :=
  {x : M | P1BStep3SymEps1Chain r ε m x (p1bStep3_t6Anchor C1 k)}

lemma p1bStep3_hopRoom_isOpen (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (k : OG.κ) {m : ℕ} (hm : 1 ≤ m) :
    IsOpen (p1bStep3_hopRoom C1 k m) :=
  p1bStep3_symEps1Chain_isOpen_left P.continuous_r hm (p1bStep3_t6Anchor C1 k)

lemma p1bStep3_H5U_subset_hopRoom (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (k : OG.κ) {m : ℕ} (hm : 1 ≤ m) :
    H5.U k ⊆ p1bStep3_hopRoom C1 k m := fun _ hx =>
  p1bStep3_symEps1Chain_mono hm (p1bStep3_symEps1Chain_of_mem_H5U (C1.T6 k) hx)

lemma p1bStep3_hopJump_update (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    {k l : OG.κ} {r_src r_tgt : ℕ} {S_orig S_curr S_next S_tgt : Set M}
    (hOrig : S_orig ⊆ p1bStep3_hopRoom C1 k r_src)
    (hTgt : S_tgt ⊆ p1bStep3_hopRoom C1 l r_tgt)
    (hCurr : S_curr ⊆ p1bStep3_hopRoom C1 k (r_src + 2 * r_tgt))
    (hHit : (S_orig ∩ S_tgt).Nonempty)
    (hNext : S_next ⊆ S_curr ∪ p1bStep3_hopRoom C1 l r_tgt) :
    S_next ⊆ p1bStep3_hopRoom C1 k (r_src + 2 * r_tgt) := by
  obtain ⟨x₀, hx₀_orig, hx₀_tgt⟩ := hHit
  intro y hy
  rcases hNext hy with hyC | hyR
  · exact hCurr hyC
  · have hjump : P1BStep3SymEps1Chain r ε (r_tgt + r_tgt + r_src) y (p1bStep3_t6Anchor C1 k) :=
      p1bStep3_symEps1Chain_jump (hOrig hx₀_orig) (hTgt hx₀_tgt) hyR
    exact p1bStep3_symEps1Chain_mono (by omega) hjump

/-- Boundary circle of any `SwarmLevel4OutletDisk` core at terminal `(k, t)` equals
`(C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support`. -/
lemma p1bStep3_outletDisk_bdyCore_eq (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (k : OG.κ) (t : (C1.T6 k).tower.Terminal)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)) :
    F.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} =
      (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support := by
  ext y; constructor
  · rintro ⟨u, hu1, rfl⟩
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hp_att : p ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    have hcol := F.collar.self_of_nhdsSet hp_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
      F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, F.disc.disc.extMap_eq] at hcol
    exact ⟨_, ⟨p, hp_att, rfl⟩, hcol⟩
  · rintro ⟨_, ⟨p, hp_att, rfl⟩, rfl⟩
    have hp := attachingCircle_iff.mp hp_att
    let u : ClosedD2 := ⟨complexToEuc2CLE_A8 p.1,
      by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm, hp.1]⟩
    have hu1 : ‖(u : Euc 2)‖ = 1 := by simp [u, hp.1]
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [u, complexTwoToEuc4CLE_A8_apply, handleToEuc4, hp.2]
    have hcol := F.collar.self_of_nhdsSet hp_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
      F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, F.disc.disc.extMap_eq] at hcol
    exact ⟨u, hu1, hcol.symm⟩

/-- Any `SwarmLevel4OutletDisk` at `a` with `open_own` and `foreign_base` has core disjoint from
the boundary circle of every distinct terminal `b ≠ a`. -/
lemma p1bStep3_outletDisk_core_disj_other_bdy (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    {a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal} (hne : a ≠ b)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 a.1).tower.terminalBoundary a.2) (C1.T6 a.1).Φ ((C1.T6 a.1).D_o a.2) ((C1.T6 a.1).U_mod a.2))
    (hopen : ∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 a.1).baseCarrier)
    (hfor : ∀ l, l ≠ a.1 → Disjoint (range F.disc.disc.core) (C1.T6 l).baseCarrier) :
    Disjoint (range F.disc.disc.core)
      ((C1.T6 b.1).Φ '' ((C1.T6 b.1).tower.terminalBoundary b.2).support) := by
  have hSb_base : (C1.T6 b.1).Φ '' ((C1.T6 b.1).tower.terminalBoundary b.2).support ⊆
      (C1.T6 b.1).baseCarrier :=
    (image_mono ((C1.T6 b.1).tower.outlet_subset b.2 |>.trans subset_union_left)).trans subset_union_left
  by_cases hk : a.1 = b.1
  · rcases a with ⟨k, t₁⟩; rcases b with ⟨l, t₂⟩; dsimp only at hk; subst hk
    have ht : t₁ ≠ t₂ := fun h => hne (by rw [h])
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hSb
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · have hcore : F.disc.disc.core u = F.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (F.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hopen u.1 hu (hcore ▸ hSb_base hSb)
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hSa : F.disc.disc.core u ∈ (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t₁).support := by
        rw [← p1bStep3_outletDisk_bdyCore_eq C1 k t₁ F]; exact ⟨u, hu1, rfl⟩
      rcases hSa with ⟨z₁, hz₁, hEq₁⟩; rcases hSb with ⟨z₂, hz₂, hEq₂⟩
      have hz₁W : z₁ ∈ (C1.T6 k).W := (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t₁ hz₁))
      have hz₂W : z₂ ∈ (C1.T6 k).W := (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t₂ hz₂))
      have hzEq := (C1.T6 k).injective hz₁W hz₂W (hEq₁.trans hEq₂.symm)
      exact Set.disjoint_left.mp
        (p1bStep3_terminalBoundary_pw (C1.T6 k).admissible (C1.T6 k).levels (C1.T6 k).uncapped_nonempty ht)
        hz₁ (hzEq ▸ hz₂)
  · exact (hfor b.1 (Ne.symm hk)).mono_right hSb_base

/-- Every Stage-0 general-position cap `S0.cap7_gp k t` lies inside the `2`-hop room around
`p1bStep3_t6Anchor C1 k`! -/
lemma p1bStep3_cap7_gp_hop2 {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (t : (C1.T6 k).tower.Terminal) :
    range (S0.cap7_gp k t).disc.disc.core ⊆ p1bStep3_hopRoom C1 k 2 := by
  intro x hx
  let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let u1 : ClosedD2 := boundaryS1ToD2 z1
  let y_bdy : M := (S0.cap7_gp k t).disc.disc.core u1
  have hu1_norm : ‖(u1 : Euc 2)‖ = 1 := by
    simp [u1, boundaryS1ToD2, z1, EuclideanSpace.norm_eq]
  have hyb_U : y_bdy ∈ H5.U k := by
    have hmem : y_bdy ∈ (C1.T6 k).Φ '' ((C1.T6 k).tower.terminalBoundary t).support := by
      rw [← p1bStep3_outletDisk_bdyCore_eq C1 k t (S0.cap7_gp k t)]
      exact ⟨u1, hu1_norm, rfl⟩
    rcases hmem with ⟨z, hz, hEq⟩
    rw [← hEq]
    exact (C1.T6 k).image_sub ⟨z, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t hz)), rfl⟩
  have h1 : P1BStep3SymEps1Chain r ε 1 x y_bdy :=
    p1bStep3_symEps1Chain_single
      (S0.cap7_small k t x ((S0.cap7_gp k t).disc.disc.range_core_subset hx)
        y_bdy ((S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _)))
      (S0.cap7_small k t y_bdy ((S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _))
        x ((S0.cap7_gp k t).disc.disc.range_core_subset hx))
  have h2 : P1BStep3SymEps1Chain r ε 1 y_bdy (p1bStep3_t6Anchor C1 k) :=
    p1bStep3_symEps1Chain_of_mem_H5U (C1.T6 k) hyb_U
  exact p1bStep3_symEps1Chain_trans h1 h2

/-- Global general-position, body-clear, obstacle-clear, uniformly `M_rad`-hop bounded family of
`SwarmLevel4OutletDisk`s on `C1.T6`. -/
structure P1BStep3GlobalCapFamily (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) (M_rad : ℕ) where
  cap : ∀ k (t : (C1.T6 k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)
  open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (cap k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier
  foreign_base : ∀ k t l, l ≠ k →
    Disjoint (range (cap k t).disc.disc.core) (C1.T6 l).baseCarrier
  obs_clear : ∀ k t, Disjoint (range (cap k t).disc.disc.core) OG.obstacleWExt
  hop : ∀ k t, range (cap k t).disc.disc.core ⊆ p1bStep3_hopRoom C1 k M_rad
  transv : ∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y : ClosedD2),
    (a, x) ≠ (b, y) → (cap a.1 a.2).disc.disc.core x = (cap b.1 b.2).disc.disc.core y →
    ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (cap a.1 a.2).disc.disc)
      (discCoreMap4D (cap b.1 b.2).disc.disc) x.1 y.1 ≠ 0 ∧
    IsManifoldTransverseAt 4
      (discCoreMap4D (cap a.1 a.2).disc.disc)
      (discCoreMap4D (cap b.1 b.2).disc.disc) x.1 y.1
  fin_dp : ∀ (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal),
    {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
      (cap a.1 a.2).disc.disc.core p.1 = (cap b.1 b.2).disc.disc.core p.2}.Finite
  no_triple : ∀ (a b c : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (x y z : ClosedD2),
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (cap a.1 a.2).disc.disc.core x = (cap b.1 b.2).disc.disc.core y →
    (cap a.1 a.2).disc.disc.core x ≠ (cap c.1 c.2).disc.disc.core z

/-- Monotonicity of `P1BStep3GlobalCapFamily` in the hop bound `M_rad`. -/
def P1BStep3GlobalCapFamily.monoHop {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (F : P1BStep3GlobalCapFamily C1 M₁) :
    P1BStep3GlobalCapFamily C1 M₂ where
  cap := F.cap
  open_own := F.open_own
  foreign_base := F.foreign_base
  obs_clear := F.obs_clear
  hop := fun k t _ hx => p1bStep3_symEps1Chain_mono hM (F.hop k t hx)
  transv := F.transv
  fin_dp := F.fin_dp
  no_triple := F.no_triple

/-- Initial `M_rad = 2` global cap family built directly from `S0.cap7_gp`. -/
def p1bStep3_globalCapFamily_of_stage0 {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) :
    P1BStep3GlobalCapFamily C1 2 where
  cap := S0.cap7_gp
  open_own := fun k t u hu hbase =>
    Set.disjoint_left.mp (S0.cap7_open_base k t k)
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr hu,
        ((S0.cap7_gp k t).disc.disc.extMap_eq
          (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
      hbase
  foreign_base := fun k t l hlk =>
    (S0.cap7_foreign_base k t l hlk.symm).mono_left (S0.cap7_gp k t).disc.disc.range_core_subset
  obs_clear := fun k t =>
    (S0.cap7_obs k t).mono_left (S0.cap7_gp k t).disc.disc.range_core_subset
  hop := fun k t => p1bStep3_cap7_gp_hop2 S0 k t
  transv := S0.cap7_transv
  fin_dp := S0.cap7_fin
  no_triple := S0.cap7_nt

lemma P1BStep3GlobalCapFamily.locallyFinite {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (hM : 2 * M_rad ≤ 99) (F : P1BStep3GlobalCapFamily C1 M_rad) :
    LocallyFinite (fun a : Σ k : OG.κ, (C1.T6 k).tower.Terminal =>
      range (F.cap a.1 a.2).disc.disc.core) := by
  have hlf := p1bStep3_hopRad_terminal_locallyFinite C1.T6 (P_term := fun _ _ => True) hM
    (fun k t => range (F.cap k t.1).disc.disc.core) (fun k t x hx => F.hop k t.1 hx)
  intro x
  obtain ⟨U, hUx, hfin⟩ := hlf x
  refine ⟨U, hUx, ?_⟩
  let f : (Σ k : OG.κ, {t : (C1.T6 k).tower.Terminal // True}) →
      (Σ k : OG.κ, (C1.T6 k).tower.Terminal) := fun a => ⟨a.1, a.2.1⟩
  refine (hfin.image f).subset ?_
  rintro ⟨k, t⟩ hne
  exact ⟨⟨k, ⟨t, trivial⟩⟩, hne, rfl⟩

/-- Protected union of all cap cores other than `a` and `b`. -/
def P1BStep3GlobalCapFamily.Kprot {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) : Set M :=
  ⋃ c : {c : Σ k : OG.κ, (C1.T6 k).tower.Terminal // c ≠ a ∧ c ≠ b},
    range (F.cap c.1.1 c.1.2).disc.disc.core

/-- Protected finite set of crossings of cap `a` with `F.Kprot a b`. -/
def P1BStep3GlobalCapFamily.Xkeep {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) : Set M :=
  range (F.cap a.1 a.2).disc.disc.core ∩ F.Kprot a b

lemma P1BStep3GlobalCapFamily.isClosed_Kprot {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (hM : 2 * M_rad ≤ 99) (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) :
    IsClosed (F.Kprot a b) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hlf : LocallyFinite (fun c : {c : Σ k : OG.κ, (C1.T6 k).tower.Terminal // c ≠ a ∧ c ≠ b} =>
      range (F.cap c.1.1 c.1.2).disc.disc.core) := fun x => by
    obtain ⟨U, hUx, hfin⟩ := F.locallyFinite hM x
    exact ⟨U, hUx, (hfin.preimage Subtype.val_injective.injOn).subset fun _ h => h⟩
  exact hlf.isClosed_iUnion fun c => (isCompact_range (F.cap c.1.1 c.1.2).disc.disc.core.continuous).isClosed

lemma P1BStep3GlobalCapFamily.Xkeep_finite {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (hM : 2 * M_rad ≤ 99) (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) :
    (F.Xkeep a b).Finite := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let hitIdx : Set (Σ k : OG.κ, (C1.T6 k).tower.Terminal) :=
    {c | (range (F.cap c.1 c.2).disc.disc.core ∩ range (F.cap a.1 a.2).disc.disc.core).Nonempty}
  have hhit_fin : hitIdx.Finite :=
    p1bStep3_sub1BC_lf_inter_compact (F.locallyFinite hM)
      (isCompact_range (F.cap a.1 a.2).disc.disc.core.continuous)
  have hsub : F.Xkeep a b ⊆ ⋃ c ∈ hitIdx ∩ {c | c ≠ a},
      (fun p : ClosedD2 × ClosedD2 => (F.cap a.1 a.2).disc.disc.core p.1) ''
        {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (c, p.2) ∧
          (F.cap a.1 a.2).disc.disc.core p.1 = (F.cap c.1 c.2).disc.disc.core p.2} := by
    rintro z ⟨⟨x, rfl⟩, hzK⟩
    rcases mem_iUnion.mp hzK with ⟨⟨c, hca, _⟩, ⟨y, hyEq⟩⟩
    refine mem_biUnion ⟨⟨_, ⟨y, hyEq⟩, ⟨x, rfl⟩⟩, hca⟩ ?_
    exact ⟨(x, y), ⟨fun h => hca (congrArg Prod.fst h).symm, hyEq.symm⟩, rfl⟩
  exact ((hhit_fin.inter_of_left _).biUnion fun c _ => (F.fin_dp a c).image _).subset hsub

lemma P1BStep3GlobalCapFamily.target_Kprot_preimage_finite {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (hM : 2 * M_rad ≤ 99) (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) :
    {u : ClosedD2 | (F.cap b.1 b.2).disc.disc.core u ∈ F.Kprot a b}.Finite := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let hitIdx : Set (Σ k : OG.κ, (C1.T6 k).tower.Terminal) :=
    {c | (range (F.cap c.1 c.2).disc.disc.core ∩ range (F.cap b.1 b.2).disc.disc.core).Nonempty}
  have hhit_fin : hitIdx.Finite :=
    p1bStep3_sub1BC_lf_inter_compact (F.locallyFinite hM)
      (isCompact_range (F.cap b.1 b.2).disc.disc.core.continuous)
  have hsub : {u : ClosedD2 | (F.cap b.1 b.2).disc.disc.core u ∈ F.Kprot a b} ⊆
      ⋃ c ∈ hitIdx ∩ {c | c ≠ b},
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (b, p.1) ≠ (c, p.2) ∧
          (F.cap b.1 b.2).disc.disc.core p.1 = (F.cap c.1 c.2).disc.disc.core p.2} := by
    intro u hu
    rcases mem_iUnion.mp hu with ⟨⟨c, _, hcb⟩, ⟨y, hyEq⟩⟩
    refine mem_biUnion ⟨⟨_, ⟨y, hyEq⟩, ⟨u, rfl⟩⟩, hcb⟩ ?_
    exact ⟨(u, y), ⟨fun h => hcb (congrArg Prod.fst h).symm, hyEq.symm⟩, rfl⟩
  exact ((hhit_fin.inter_of_left _).biUnion fun c _ => (F.fin_dp b c).image Prod.fst).subset hsub

lemma P1BStep3GlobalCapFamily.disj_inter_Kprot {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (F : P1BStep3GlobalCapFamily C1 M_rad)
    {a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal} (hab : a ≠ b) :
    Disjoint (range (F.cap a.1 a.2).disc.disc.core ∩ range (F.cap b.1 b.2).disc.disc.core)
      (F.Kprot a b) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨x, rfl⟩, ⟨y, hyEq⟩⟩ hzK
  rcases mem_iUnion.mp hzK with ⟨⟨c, hca, hcb⟩, ⟨w, hwEq⟩⟩
  exact F.no_triple a b c x y w
    (fun h => hab (congrArg Prod.fst h))
    (fun h => hca (congrArg Prod.fst h).symm)
    (fun h => hcb (congrArg Prod.fst h).symm)
    hyEq.symm hwEq.symm

lemma P1BStep3GlobalCapFamily.disj_bdy_Kprot {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) :
    Disjoint ((C1.T6 b.1).Φ '' ((C1.T6 b.1).tower.terminalBoundary b.2).support) (F.Kprot a b) :=
  disjoint_iUnion_right.mpr fun c =>
    (p1bStep3_outletDisk_core_disj_other_bdy C1 c.2.2 (F.cap c.1.1 c.1.2)
      (F.open_own c.1.1 c.1.2) (F.foreign_base c.1.1 c.1.2)).symm

lemma P1BStep3GlobalCapFamily.Xkeep_disj_base {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {M_rad : ℕ} (F : P1BStep3GlobalCapFamily C1 M_rad)
    (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal) :
    Disjoint (F.Xkeep a b) (C1.T6 b.1).baseCarrier := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨x, rfl⟩, hzK⟩ hbase
  rcases mem_iUnion.mp hzK with ⟨⟨c, hca, _⟩, ⟨y, hyEq⟩⟩
  have hx_lt : ‖x.1‖ < 1 :=
    (F.transv a c x y (fun h => hca (congrArg Prod.fst h).symm) hyEq.symm).1
  by_cases hkab : b.1 = a.1
  · rw [hkab] at hbase
    have hcore : (F.cap a.1 a.2).disc.disc.core x =
        (F.cap a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (x.1, 0)) :=
      ((F.cap a.1 a.2).disc.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    exact F.open_own a.1 a.2 x.1 hx_lt (hcore ▸ hbase)
  · exact Set.disjoint_left.mp (F.foreign_base a.1 a.2 b.1 hkab) ⟨x, rfl⟩ hbase

/-- Minimal postcondition of clearing cap `a` off target cap `b ≠ a` inside `Ω_room` while
protecting `K_prot` and `X_keep`. -/
structure P1BStep3ClearPairResult (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    {a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 a.1).tower.terminalBoundary a.2) (C1.T6 a.1).Φ ((C1.T6 a.1).D_o a.2) ((C1.T6 a.1).U_mod a.2))
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 b.1).tower.terminalBoundary b.2) (C1.T6 b.1).Φ ((C1.T6 b.1).D_o b.2) ((C1.T6 b.1).U_mod b.2))
    (K_prot X_keep Ω_room : Set M) where
  C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
    ((C1.T6 a.1).tower.terminalBoundary a.2) (C1.T6 a.1).Φ ((C1.T6 a.1).D_o a.2) ((C1.T6 a.1).U_mod a.2)
  O_X : Set M
  hOX_open : IsOpen O_X
  hX_sub : X_keep ⊆ O_X
  core_sub : range C'.disc.disc.core ⊆ range C.disc.disc.core ∪ Ω_room
  disj_G : Disjoint (range C'.disc.disc.core) (range G.disc.disc.core)
  open_own : ∀ u : Euc2, ‖u‖ < 1 →
    C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 a.1).baseCarrier
  foreign_base : ∀ l, l ≠ a.1 → Disjoint (range C'.disc.disc.core) (C1.T6 l).baseCarrier
  obs_clear : Disjoint (range C'.disc.disc.core) OG.obstacleWExt
  dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite
  eq_on_Kprot : ∀ u : ClosedD2, C'.disc.disc.core u ∈ K_prot → C'.disc.disc.core u = C.disc.disc.core u
  germ_on_OX : ∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
    discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc

/-- Helper: replace a single entry `(ka, ta)` in a terminal-indexed cap family. -/
private def p1bStep3_updateCap (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (cap : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (ka : OG.κ) (ta : (C1.T6 ka).tower.Terminal)
    (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 ka).tower.terminalBoundary ta) (C1.T6 ka).Φ ((C1.T6 ka).D_o ta) ((C1.T6 ka).U_mod ta)) :
    ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t) :=
  fun k t => by
    classical
    by_cases hk : k = ka
    · subst hk
      by_cases ht : t = ta
      · subst ht; exact C'
      · exact cap k t
    · exact cap k t

private lemma p1bStep3_updateCap_self (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (cap : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (ka : OG.κ) (ta : (C1.T6 ka).tower.Terminal)
    (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 ka).tower.terminalBoundary ta) (C1.T6 ka).Φ ((C1.T6 ka).D_o ta) ((C1.T6 ka).U_mod ta)) :
    p1bStep3_updateCap C1 cap ka ta C' ka ta = C' := by
  simp [p1bStep3_updateCap]

private lemma p1bStep3_updateCap_ne (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (cap : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    {ka : OG.κ} {ta : (C1.T6 ka).tower.Terminal}
    (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 ka).tower.terminalBoundary ta) (C1.T6 ka).Φ ((C1.T6 ka).D_o ta) ((C1.T6 ka).U_mod ta))
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ ⟨ka, ta⟩) :
    p1bStep3_updateCap C1 cap ka ta C' k t = cap k t := by
  dsimp only [p1bStep3_updateCap]
  by_cases hk : k = ka
  · subst hk
    have ht : t ≠ ta := fun h => hne (by rw [h])
    simp [ht]
  · simp [hk]

/-- **Single-Cap Update Preservation Theorem (`p1bStep3_capFamily_replace_single`)**:
Replacing cap `a` in `F` by `R.C'` (for `R : P1BStep3ClearPairResult C1 (F.cap a) (F.cap b) (F.Kprot a b) (F.Xkeep a b) Ω_room`):
1. Preserves ALL `P1BStep3GlobalCapFamily` invariants (`open_own`, `foreign_base`, `obs_clear`,
   `hop`, `transv`, `fin_dp`, `no_triple`)!
2. Leaves `F'.cap c = F.cap c` for all `c ≠ a`!
3. Achieves `Disjoint (range (F'.cap a).core) (range (F'.cap b).core)`!
4. Preserves **exact** intersection sets `range (F'.cap a).core ∩ range (F'.cap c).core =
   range (F.cap a).core ∩ range (F.cap c).core` for every `c ≠ a, c ≠ b`! -/
theorem p1bStep3_capFamily_replace_single
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} {M_rad : ℕ}
    (F : P1BStep3GlobalCapFamily C1 M_rad)
    {a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal} (hab : a ≠ b)
    {Ω_room : Set M}
    (R : P1BStep3ClearPairResult C1 (F.cap a.1 a.2) (F.cap b.1 b.2) (F.Kprot a b) (F.Xkeep a b) Ω_room)
    (hHop_a : range R.C'.disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 M_rad) :
    ∃ F' : P1BStep3GlobalCapFamily C1 M_rad,
      F'.cap a.1 a.2 = R.C' ∧
      (∀ (c : Σ k : OG.κ, (C1.T6 k).tower.Terminal), c ≠ a → F'.cap c.1 c.2 = F.cap c.1 c.2) ∧
      Disjoint (range (F'.cap a.1 a.2).disc.disc.core) (range (F'.cap b.1 b.2).disc.disc.core) ∧
      (∀ (c : Σ k : OG.κ, (C1.T6 k).tower.Terminal), c ≠ a → c ≠ b →
        range (F'.cap a.1 a.2).disc.disc.core ∩ range (F'.cap c.1 c.2).disc.disc.core =
          range (F.cap a.1 a.2).disc.disc.core ∩ range (F.cap c.1 c.2).disc.disc.core) := by
  classical
  let cap' := p1bStep3_updateCap C1 F.cap a.1 a.2 R.C'
  have hcap_a : cap' a.1 a.2 = R.C' := p1bStep3_updateCap_self C1 F.cap a.1 a.2 R.C'
  have hcap_ne : ∀ (c : Σ k : OG.κ, (C1.T6 k).tower.Terminal), c ≠ a → cap' c.1 c.2 = F.cap c.1 c.2 :=
    fun c hc => p1bStep3_updateCap_ne C1 F.cap R.C' hc
  -- Helper: local germ equality of `R.C'` with `F.cap a` at any `u` with `(F.cap a).core u ∈ Xkeep`
  have hgerm_a : ∀ u : ClosedD2, (F.cap a.1 a.2).disc.disc.core u ∈ F.Xkeep a b →
      discCoreMap4D R.C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (F.cap a.1 a.2).disc.disc :=
    fun u hu => R.germ_on_OX u (R.hX_sub hu)
  -- Helper: `R.C'.core x = (F.cap c).core y` (`c ≠ a`) iff `(F.cap a).core x = (F.cap c).core y`
  have hcross_eq : ∀ (c : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (_ : c ≠ a) (x y : ClosedD2),
      R.C'.disc.disc.core x = (F.cap c.1 c.2).disc.disc.core y →
      c ≠ b ∧ (F.cap a.1 a.2).disc.disc.core x = (F.cap c.1 c.2).disc.disc.core y ∧
        (F.cap a.1 a.2).disc.disc.core x ∈ F.Xkeep a b := by
    intro c hca x y hEq
    have hcb : c ≠ b := by
      rintro rfl
      exact Set.disjoint_left.mp R.disj_G ⟨x, rfl⟩ ⟨y, hEq.symm⟩
    have hK : R.C'.disc.disc.core x ∈ F.Kprot a b :=
      mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, ⟨y, hEq.symm⟩⟩
    have hax : R.C'.disc.disc.core x = (F.cap a.1 a.2).disc.disc.core x := R.eq_on_Kprot x hK
    exact ⟨hcb, hax.symm.trans hEq, ⟨⟨x, rfl⟩, hax ▸ hK⟩⟩
  -- Helper: converse for `c ≠ a, c ≠ b`
  have hcross_conv : ∀ (c : Σ k : OG.κ, (C1.T6 k).tower.Terminal) (_ : c ≠ a) (_ : c ≠ b)
      (x y : ClosedD2), (F.cap a.1 a.2).disc.disc.core x = (F.cap c.1 c.2).disc.disc.core y →
      R.C'.disc.disc.core x = (F.cap c.1 c.2).disc.disc.core y := by
    intro c hca hcb x y hEq
    have hX : (F.cap a.1 a.2).disc.disc.core x ∈ F.Xkeep a b :=
      ⟨⟨x, rfl⟩, mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, ⟨y, hEq.symm⟩⟩⟩
    have h1 := (hgerm_a x hX).eq_of_nhds
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h1
    exact h1.trans hEq
  let F' : P1BStep3GlobalCapFamily C1 M_rad := {
    cap := cap'
    open_own := fun k t u hu => by
      by_cases h : (⟨k, t⟩ : Σ k, (C1.T6 k).tower.Terminal) = a
      · rcases a with ⟨ka, ta⟩; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hheq⟩; cases eq_of_heq hheq
        rw [hcap_a]; exact R.open_own u hu
      · rw [hcap_ne ⟨k, t⟩ h]; exact F.open_own k t u hu
    foreign_base := fun k t l hlk => by
      by_cases h : (⟨k, t⟩ : Σ k, (C1.T6 k).tower.Terminal) = a
      · rcases a with ⟨ka, ta⟩; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hheq⟩; cases eq_of_heq hheq
        rw [hcap_a]; exact R.foreign_base l hlk
      · rw [hcap_ne ⟨k, t⟩ h]; exact F.foreign_base k t l hlk
    obs_clear := fun k t => by
      by_cases h : (⟨k, t⟩ : Σ k, (C1.T6 k).tower.Terminal) = a
      · rcases a with ⟨ka, ta⟩; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hheq⟩; cases eq_of_heq hheq
        rw [hcap_a]; exact R.obs_clear
      · rw [hcap_ne ⟨k, t⟩ h]; exact F.obs_clear k t
    hop := fun k t => by
      by_cases h : (⟨k, t⟩ : Σ k, (C1.T6 k).tower.Terminal) = a
      · rcases a with ⟨ka, ta⟩; simp only [Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hheq⟩; cases eq_of_heq hheq
        rw [hcap_a]; exact hHop_a
      · rw [hcap_ne ⟨k, t⟩ h]; exact F.hop k t
    transv := fun c₁ c₂ x y hne hEq => by
      rcases eq_or_ne c₁ a with rfl | h1
      · rcases eq_or_ne c₂ c₁ with rfl | h2
        · rw [hcap_a] at hEq ⊢
          have hxy : x.1 ≠ y.1 := fun h => hne (by rw [Subtype.ext h])
          have hEq' : discCoreMap4D R.C'.disc.disc x.1 = discCoreMap4D R.C'.disc.disc y.1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
          have hdp := R.C'.dp_open x.1 x.2 y.1 y.2 hxy hEq'
          have htr := R.C'.transverse x.1 x.2 y.1 y.2 hxy hEq'
          exact ⟨hdp.1, hdp.2, (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr htr, htr⟩
        · rw [hcap_a, hcap_ne c₂ h2] at hEq ⊢
          obtain ⟨_, hOldEq, hX⟩ := hcross_eq c₂ h2 x y hEq
          have htr := F.transv c₁ c₂ x y hne hOldEq
          have hg := hgerm_a x hX
          refine ⟨htr.1, htr.2.1, ?_, ?_⟩
          · rw [p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds P.orient hg EventuallyEq.rfl]
            exact htr.2.2.1
          · exact p1bStep3_sub1BC_isManifoldTransverseAt_congr_nhds hg.symm EventuallyEq.rfl htr.2.2.2
      · rcases eq_or_ne c₂ a with rfl | h2
        · rw [hcap_ne c₁ h1, hcap_a] at hEq ⊢
          obtain ⟨_, hOldEq, hX⟩ := hcross_eq c₁ h1 y x hEq.symm
          have htr := F.transv c₁ c₂ x y hne hOldEq.symm
          have hg := hgerm_a y hX
          refine ⟨htr.1, htr.2.1, ?_, ?_⟩
          · rw [p1bStep3_sub1BC_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hg]
            exact htr.2.2.1
          · exact p1bStep3_sub1BC_isManifoldTransverseAt_congr_nhds EventuallyEq.rfl hg.symm htr.2.2.2
        · rw [hcap_ne c₁ h1, hcap_ne c₂ h2] at hEq ⊢
          exact F.transv c₁ c₂ x y hne hEq
    fin_dp := fun c₁ c₂ => by
      rcases eq_or_ne c₁ a with rfl | h1
      · rcases eq_or_ne c₂ c₁ with rfl | h2
        · rw [hcap_a]
          exact R.dp_fin.subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (by rw [h]), hEq⟩
        · rw [hcap_a, hcap_ne c₂ h2]
          exact (F.fin_dp c₁ c₂).subset fun p ⟨hne, hEq⟩ =>
            ⟨hne, (hcross_eq c₂ h2 p.1 p.2 hEq).2.1⟩
      · rcases eq_or_ne c₂ a with rfl | h2
        · rw [hcap_ne c₁ h1, hcap_a]
          exact (F.fin_dp c₁ c₂).subset fun p ⟨hne, hEq⟩ =>
            ⟨hne, (hcross_eq c₁ h1 p.2 p.1 hEq.symm).2.1.symm⟩
        · rw [hcap_ne c₁ h1, hcap_ne c₂ h2]
          exact F.fin_dp c₁ c₂
    no_triple := fun c₁ c₂ c₃ x y z h12 h13 h23 hEq12 hEq13 => by
      by_cases ha1 : c₁ = a
      · by_cases ha2 : c₂ = a
        · by_cases ha3 : c₃ = a
          · rw [ha1, ha2, hcap_a] at hEq12; rw [ha1, ha3, hcap_a] at hEq13
            have h12' : discCoreMap4D R.C'.disc.disc x.1 = discCoreMap4D R.C'.disc.disc y.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq12
            have h13' : discCoreMap4D R.C'.disc.disc x.1 = discCoreMap4D R.C'.disc.disc z.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq13
            rcases R.C'.no_triple x.1 x.2 y.1 y.2 z.1 z.2 h12' h13' with h | h | h
            · exact h12 (Prod.ext (ha1.trans ha2.symm) (Subtype.ext h))
            · exact h13 (Prod.ext (ha1.trans ha3.symm) (Subtype.ext h))
            · exact h23 (Prod.ext (ha2.trans ha3.symm) (Subtype.ext h))
          · rw [ha1, ha2, hcap_a] at hEq12; rw [ha1, hcap_a, hcap_ne c₃ ha3] at hEq13
            have hxz := (hcross_eq c₃ ha3 x z hEq13).2.1
            have hyz := (hcross_eq c₃ ha3 y z (hEq12.symm.trans hEq13)).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha1, ha2]; exact hxz.trans hyz.symm) (by rw [ha1]; exact hxz)
        · by_cases ha3 : c₃ = a
          · rw [ha1, hcap_a, hcap_ne c₂ ha2] at hEq12; rw [ha1, ha3, hcap_a] at hEq13
            have hxy := (hcross_eq c₂ ha2 x y hEq12).2.1
            have hzy := (hcross_eq c₂ ha2 z y (hEq13.symm.trans hEq12)).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha1]; exact hxy) (by rw [ha1, ha3]; exact hxy.trans hzy.symm)
          · rw [ha1, hcap_a, hcap_ne c₂ ha2] at hEq12; rw [ha1, hcap_a, hcap_ne c₃ ha3] at hEq13
            have hxy := (hcross_eq c₂ ha2 x y hEq12).2.1
            have hxz := (hcross_eq c₃ ha3 x z hEq13).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha1]; exact hxy) (by rw [ha1]; exact hxz)
      · by_cases ha2 : c₂ = a
        · by_cases ha3 : c₃ = a
          · rw [hcap_ne c₁ ha1, ha2, hcap_a] at hEq12; rw [hcap_ne c₁ ha1, ha3, hcap_a] at hEq13
            have hyx := (hcross_eq c₁ ha1 y x hEq12.symm).2.1
            have hzx := (hcross_eq c₁ ha1 z x hEq13.symm).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha2]; exact hyx.symm) (by rw [ha3]; exact hzx.symm)
          · rw [hcap_ne c₁ ha1, ha2, hcap_a] at hEq12; rw [hcap_ne c₁ ha1, hcap_ne c₃ ha3] at hEq13
            have hyx := (hcross_eq c₁ ha1 y x hEq12.symm).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              (by rw [ha2]; exact hyx.symm) hEq13
        · by_cases ha3 : c₃ = a
          · rw [hcap_ne c₁ ha1, hcap_ne c₂ ha2] at hEq12; rw [hcap_ne c₁ ha1, ha3, hcap_a] at hEq13
            have hzx := (hcross_eq c₁ ha1 z x hEq13.symm).2.1
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23
              hEq12 (by rw [ha3]; exact hzx.symm)
          · rw [hcap_ne c₁ ha1, hcap_ne c₂ ha2] at hEq12; rw [hcap_ne c₁ ha1, hcap_ne c₃ ha3] at hEq13
            exact F.no_triple c₁ c₂ c₃ x y z h12 h13 h23 hEq12 hEq13
  }
  refine ⟨F', hcap_a, hcap_ne, ?_, fun c hca hcb => ?_⟩
  · change Disjoint (range (cap' a.1 a.2).disc.disc.core) (range (cap' b.1 b.2).disc.disc.core)
    rw [hcap_a, hcap_ne b hab.symm]; exact R.disj_G
  · change range (cap' a.1 a.2).disc.disc.core ∩ range (cap' c.1 c.2).disc.disc.core = _
    rw [hcap_a, hcap_ne c hca]
    ext z; constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hyEq⟩⟩
      exact ⟨⟨x, (hcross_eq c hca x y hyEq.symm).2.1.trans hyEq⟩, ⟨y, hyEq⟩⟩
    · rintro ⟨⟨x, rfl⟩, ⟨y, hyEq⟩⟩
      exact ⟨⟨x, (hcross_conv c hca hcb x y hyEq.symm).trans hyEq⟩, ⟨y, hyEq⟩⟩

end GlobalCapFamily

/-! ## Section 3 — Abstract Unified Single-Pass & 3-Pass Enumeration Drivers -/

section AbstractUnified3PassDriver

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Abstract single-pair clearing oracle over any `P1BStep3GlobalCapFamily`: given `(F, a, b, Ω)`
with `a ≠ b`, `IsOpen Ω`, and `range (F.cap b).core ∪ H5.U b.1 ⊆ Ω`, clears `F.cap a` off
`F.cap b` inside `Ω` protecting `F.Kprot a b` and `F.Xkeep a b`. -/
def P1BStep3AbstractClearOracle (C1 : P1BDirectOneStoreyCappedTowerV2 D H5) : Prop :=
  ∀ {M_rad : ℕ}, 2 * M_rad ≤ 99 →
    ∀ (F : P1BStep3GlobalCapFamily C1 M_rad)
      (a b : Σ k : OG.κ, (C1.T6 k).tower.Terminal),
      a ≠ b →
      ∀ (Ω_room : Set M), IsOpen Ω_room →
        range (F.cap b.1 b.2).disc.disc.core ∪ H5.U b.1 ⊆ Ω_room →
        Nonempty (P1BStep3ClearPairResult C1 (F.cap a.1 a.2) (F.cap b.1 b.2)
          (F.Kprot a b) (F.Xkeep a b) Ω_room)

/-- **Inner Finite-Target Loop (`p1bStep3_clear_single_cap_off_finset`)**:
Clears one cap `a` off a finite set `S : Finset Idx` of target caps (`b ≠ a`), with ZERO
sequential hop blowup (`r_src + 2 * r_tgt` hops) and exact preservation of intersections with
all caps outside `S ∪ {a}`! -/
lemma p1bStep3_clear_single_cap_off_finset
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hOracle : P1BStep3AbstractClearOracle C1)
    {M_rad r_src r_tgt : ℕ}
    (hM : 2 * M_rad ≤ 99) (hrtgt1 : 1 ≤ r_tgt) (hNew_le : r_src + 2 * r_tgt ≤ M_rad)
    (F₀ : P1BStep3GlobalCapFamily C1 M_rad)
    (a : Σ k : OG.κ, (C1.T6 k).tower.Terminal)
    (ha_hop : range (F₀.cap a.1 a.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 r_src)
    (S : Finset (Σ k : OG.κ, (C1.T6 k).tower.Terminal))
    (hS_ne : ∀ b ∈ S, b ≠ a)
    (hS_hop : ∀ b ∈ S, range (F₀.cap b.1 b.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 b.1 r_tgt) :
    ∃ F₁ : P1BStep3GlobalCapFamily C1 M_rad,
      (∀ c, c ≠ a → F₁.cap c.1 c.2 = F₀.cap c.1 c.2) ∧
      range (F₁.cap a.1 a.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 (r_src + 2 * r_tgt) ∧
      (∀ b ∈ S, Disjoint (range (F₁.cap a.1 a.2).disc.disc.core) (range (F₁.cap b.1 b.2).disc.disc.core)) ∧
      (∀ c, c ≠ a → c ∉ S →
        range (F₁.cap a.1 a.2).disc.disc.core ∩ range (F₁.cap c.1 c.2).disc.disc.core =
          range (F₀.cap a.1 a.2).disc.disc.core ∩ range (F₀.cap c.1 c.2).disc.disc.core) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F₀, fun _ _ => rfl, ?_, fun _ hb => (Finset.notMem_empty _ hb).elim, fun _ _ _ => rfl⟩
    exact ha_hop.trans (fun _ hx => p1bStep3_symEps1Chain_mono (by omega) hx)
  | @insert b T hbT ih =>
    have hT_ne : ∀ c ∈ T, c ≠ a := fun c hc => hS_ne c (Finset.mem_insert_of_mem hc)
    have hT_hop : ∀ c ∈ T, range (F₀.cap c.1 c.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 c.1 r_tgt :=
      fun c hc => hS_hop c (Finset.mem_insert_of_mem hc)
    obtain ⟨F_T, hFT_ne, hFT_hop, hFT_disj, hFT_keep⟩ := ih hT_ne hT_hop
    have hba : b ≠ a := hS_ne b (Finset.mem_insert_self b T)
    have hb_eq : F_T.cap b.1 b.2 = F₀.cap b.1 b.2 := hFT_ne b hba
    have hb_hop : range (F_T.cap b.1 b.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 b.1 r_tgt :=
      hb_eq ▸ hS_hop b (Finset.mem_insert_self b T)
    by_cases hHit : (range (F_T.cap a.1 a.2).disc.disc.core ∩ range (F_T.cap b.1 b.2).disc.disc.core).Nonempty
    · have hHit0 : (range (F₀.cap a.1 a.2).disc.disc.core ∩ range (F₀.cap b.1 b.2).disc.disc.core).Nonempty := by
        have hEq := hFT_keep b hba hbT
        rw [hEq] at hHit
        exact hHit
      let Ω_room : Set M := p1bStep3_hopRoom C1 b.1 r_tgt
      have hΩ_open : IsOpen Ω_room := p1bStep3_hopRoom_isOpen C1 b.1 hrtgt1
      have hΩ_sub : range (F_T.cap b.1 b.2).disc.disc.core ∪ H5.U b.1 ⊆ Ω_room :=
        union_subset hb_hop (p1bStep3_H5U_subset_hopRoom C1 b.1 hrtgt1)
      obtain ⟨R⟩ := hOracle hM F_T a b hba.symm Ω_room hΩ_open hΩ_sub
      have hR_hop_new : range R.C'.disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 (r_src + 2 * r_tgt) :=
        p1bStep3_hopJump_update C1 ha_hop (hS_hop b (Finset.mem_insert_self b T))
          hFT_hop hHit0 R.core_sub
      have hR_hop_M : range R.C'.disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 M_rad :=
        hR_hop_new.trans (fun _ hx => p1bStep3_symEps1Chain_mono hNew_le hx)
      obtain ⟨F₁, hF₁_a, hF₁_ne, hF₁_disj_b, hF₁_keep⟩ :=
        p1bStep3_capFamily_replace_single F_T hba.symm R hR_hop_M
      refine ⟨F₁, fun c hc => (hF₁_ne c hc).trans (hFT_ne c hc), hF₁_a ▸ hR_hop_new, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · exact hF₁_disj_b
        · have hca : c ≠ a := hT_ne c hcT
          have hcb : c ≠ b := fun h => hbT (h ▸ hcT)
          rw [Set.disjoint_iff_inter_eq_empty, hF₁_keep c hca hcb]
          exact Set.disjoint_iff_inter_eq_empty.mp (hFT_disj c hcT)
      · intro c hca hcnot
        have hcb : c ≠ b := fun h => hcnot (h ▸ Finset.mem_insert_self b T)
        have hcT : c ∉ T := fun h => hcnot (Finset.mem_insert_of_mem h)
        exact (hF₁_keep c hca hcb).trans (hFT_keep c hca hcT)
    · rw [Set.not_nonempty_iff_eq_empty] at hHit
      refine ⟨F_T, hFT_ne, hFT_hop, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcT
        · exact Set.disjoint_iff_inter_eq_empty.mpr hHit
        · exact hFT_disj c hcT
      · intro c hca hcnot
        exact hFT_keep c hca (fun h => hcnot (Finset.mem_insert_of_mem h))

/-- **Unified Countable Locally-Finite Single-Pass Driver (`p1bStep3_unified_singlePass`)**:
Given ANY starting global general-position family `F₀` (uniformly `M₀`-hop bounded), source selector
`isSrc : Idx → Bool`, target selector `isTgt : Idx → Bool`, and either:
- **Self-separation mode (`hMode = Or.inl rfl`)**: `isSrc = isTgt` (clears every distinct pair in `isSrc`), OR
- **Cross-separation mode (`hMode = Or.inr hDisj`)**: `∀ c, ¬(isSrc c = true ∧ isTgt c = true)` (clears
  every `isSrc` cap off every `isTgt` cap),
executes ONE deterministic `Nat.rec` stabilization pass producing `F_out` with:
1. Every `c` with `isSrc c = false` UNCHANGED (`F_out.cap c = F₀.cap c`)!
2. Every `c` with `isSrc c = true` having hop radius `≤ r_src + 2 * r_tgt` (ZERO sequential blowup!)!
3. Every `(a, b)` with `a ≠ b`, `isSrc a = true`, `isTgt b = true` globally core-disjoint!
4. Every previously disjoint pair `(c₁, c₂)` of `F₀` STILL core-disjoint!
5. Global general position `(transv, fin_dp, no_triple)` preserved across ALL `Idx`! -/
theorem p1bStep3_unified_singlePass
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hOracle : P1BStep3AbstractClearOracle C1)
    {M₀ r_src r_tgt : ℕ}
    (hrtgt1 : 1 ≤ r_tgt)
    (hBudget : 2 * max M₀ (r_src + 2 * r_tgt) ≤ 99)
    (F₀ : P1BStep3GlobalCapFamily C1 M₀)
    (isSrc isTgt : (Σ k : OG.κ, (C1.T6 k).tower.Terminal) → Bool)
    (hMode : isSrc = isTgt ∨ ∀ c, ¬(isSrc c = true ∧ isTgt c = true))
    (hSrc_hop : ∀ a, isSrc a = true →
      range (F₀.cap a.1 a.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 r_src)
    (hTgt_hop : ∀ b, isTgt b = true →
      range (F₀.cap b.1 b.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 b.1 r_tgt) :
    ∃ F_out : P1BStep3GlobalCapFamily C1 (max M₀ (r_src + 2 * r_tgt)),
      (∀ c, isSrc c = false → F_out.cap c.1 c.2 = F₀.cap c.1 c.2) ∧
      (∀ a, isSrc a = true →
        range (F_out.cap a.1 a.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 (r_src + 2 * r_tgt)) ∧
      (∀ a b, a ≠ b → isSrc a = true → isTgt b = true →
        Disjoint (range (F_out.cap a.1 a.2).disc.disc.core)
          (range (F_out.cap b.1 b.2).disc.disc.core)) ∧
      (∀ (c₁ c₂ : Σ k : OG.κ, (C1.T6 k).tower.Terminal),
        Disjoint (range (F₀.cap c₁.1 c₁.2).disc.disc.core) (range (F₀.cap c₂.1 c₂.2).disc.disc.core) →
        Disjoint (range (F_out.cap c₁.1 c₁.2).disc.disc.core) (range (F_out.cap c₂.1 c₂.2).disc.disc.core)) := by
  classical
  let Idx := Σ k : OG.κ, (C1.T6 k).tower.Terminal
  have : Countable Idx := p1bStep3_t6_terminals_countable C1.T6
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat Idx
  let M_max : ℕ := max M₀ (r_src + 2 * r_tgt)
  let F_init : P1BStep3GlobalCapFamily C1 M_max := F₀.monoHop (le_max_left _ _)
  let ShouldClear (a b : Idx) : Prop :=
    isTgt b = true ∧ (isSrc = isTgt → enum a < enum b)
  have hSC_ne : ∀ a b, isSrc a = true → ShouldClear a b → b ≠ a := by
    intro a b ha ⟨hbT, hord⟩ hEq
    subst hEq
    rcases hMode with hEqMode | hDisjMode
    · exact Nat.lt_irrefl _ (hord hEqMode)
    · exact hDisjMode b ⟨ha, hbT⟩
  have hSC_untouched : ∀ n a b, enum a = n → ShouldClear a b → isSrc b = false ∨ n < enum b := by
    intro n a b han ⟨hbT, hord⟩
    rcases hMode with hEqMode | hDisjMode
    · exact Or.inr (han ▸ hord hEqMode)
    · left
      by_contra hnb
      have hbS : isSrc b = true := Bool.eq_true_of_not_eq_false hnb
      exact hDisjMode b ⟨hbS, hbT⟩
  -- Inductive state at step `n`
  let Inv (n : ℕ) (F : P1BStep3GlobalCapFamily C1 M_max) : Prop :=
    (∀ c, (isSrc c = false ∨ n ≤ enum c) → F.cap c.1 c.2 = F₀.cap c.1 c.2) ∧
    (∀ c, isSrc c = true → enum c < n →
      range (F.cap c.1 c.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 c.1 (r_src + 2 * r_tgt)) ∧
    (∀ a b, isSrc a = true → enum a < n → ShouldClear a b →
      Disjoint (range (F.cap a.1 a.2).disc.disc.core) (range (F.cap b.1 b.2).disc.disc.core)) ∧
    (∀ (c₁ c₂ : Idx),
      Disjoint (range (F₀.cap c₁.1 c₁.2).disc.disc.core) (range (F₀.cap c₂.1 c₂.2).disc.disc.core) →
      Disjoint (range (F.cap c₁.1 c₁.2).disc.disc.core) (range (F.cap c₂.1 c₂.2).disc.disc.core))
  have hInv0 : Inv 0 F_init :=
    ⟨fun _ _ => rfl, fun _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ h _ => (Nat.not_lt_zero _ h).elim, fun _ _ hd => hd⟩
  have hStep : ∀ n (F : P1BStep3GlobalCapFamily C1 M_max), Inv n F →
      ∃ F' : P1BStep3GlobalCapFamily C1 M_max,
        Inv (n + 1) F' ∧
        (∀ c, (isSrc c = false ∨ enum c ≠ n) → F'.cap c.1 c.2 = F.cap c.1 c.2) := by
    intro n F ⟨hUnt, hHopDone, hClrDone, hPresDisj⟩
    by_cases hex : ∃ a : Idx, isSrc a = true ∧ enum a = n
    · obtain ⟨a, haSrc, haEnum⟩ := hex
      have ha_unt : F.cap a.1 a.2 = F₀.cap a.1 a.2 := hUnt a (Or.inr haEnum.symm.le)
      have ha_hop : range (F.cap a.1 a.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 a.1 r_src :=
        ha_unt ▸ hSrc_hop a haSrc
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      let hitSet : Set Idx :=
        {b : Idx | ShouldClear a b ∧
          (range (F.cap b.1 b.2).disc.disc.core ∩ range (F.cap a.1 a.2).disc.disc.core).Nonempty}
      have hhit_fin : hitSet.Finite :=
        (p1bStep3_sub1BC_lf_inter_compact (F.locallyFinite hBudget)
          (isCompact_range (F.cap a.1 a.2).disc.disc.core.continuous)).subset fun _ hb => hb.2
      let S : Finset Idx := hhit_fin.toFinset
      have hS_ne : ∀ b ∈ S, b ≠ a := fun b hb =>
        hSC_ne a b haSrc (hhit_fin.mem_toFinset.mp hb).1
      have hS_hop : ∀ b ∈ S, range (F.cap b.1 b.2).disc.disc.core ⊆ p1bStep3_hopRoom C1 b.1 r_tgt := by
        intro b hb
        have hsc : ShouldClear a b := (hhit_fin.mem_toFinset.mp hb).1
        have hbu : F.cap b.1 b.2 = F₀.cap b.1 b.2 := by
          rcases hSC_untouched n a b haEnum hsc with hbf | hblt
          · exact hUnt b (Or.inl hbf)
          · exact hUnt b (Or.inr hblt.le)
        rw [hbu]; exact hTgt_hop b hsc.1
      obtain ⟨F', hF'_ne, hF'_hop, hF'_disj, hF'_keep⟩ :=
        p1bStep3_clear_single_cap_off_finset hOracle hBudget hrtgt1 (le_max_right _ _)
          F a ha_hop S hS_ne hS_hop
      have hF'_eq_non_a : ∀ c, (isSrc c = false ∨ enum c ≠ n) → F'.cap c.1 c.2 = F.cap c.1 c.2 := by
        intro c hc
        refine hF'_ne c fun hEq => ?_
        subst hEq
        rcases hc with hcf | hcn
        · rw [haSrc] at hcf; cases hcf
        · exact hcn haEnum
      refine ⟨F', ⟨?_, ?_, ?_, ?_⟩, hF'_eq_non_a⟩
      · intro c hc
        have hca : c ≠ a := by
          rintro rfl
          rcases hc with hcf | hge
          · rw [haSrc] at hcf; cases hcf
          · omega
        rw [hF'_ne c hca]
        refine hUnt c ?_
        rcases hc with hcf | hge
        · exact Or.inl hcf
        · exact Or.inr (by omega)
      · intro c hcSrc hclt
        by_cases hca : c = a
        · subst hca; exact hF'_hop
        · rw [hF'_ne c hca]
          have hcn : enum c ≠ n := fun h => hca (henum_inj (h.trans haEnum.symm))
          exact hHopDone c hcSrc (by omega)
      · intro x y hxSrc hxlt hsc
        by_cases hxa : x = a
        · subst hxa
          by_cases hyS : y ∈ S
          · exact hF'_disj y hyS
          · have hya : y ≠ x := hSC_ne x y hxSrc hsc
            have hEmpty : range (F.cap x.1 x.2).disc.disc.core ∩ range (F.cap y.1 y.2).disc.disc.core = ∅ := by
              by_contra hne
              obtain ⟨z, hzx, hzy⟩ := Set.nonempty_iff_ne_empty.mpr hne
              exact hyS (hhit_fin.mem_toFinset.mpr ⟨hsc, ⟨z, hzy, hzx⟩⟩)
            rw [Set.disjoint_iff_inter_eq_empty, hF'_keep y hya hyS, hEmpty]
        · have hxn : enum x ≠ n := fun h => hxa (henum_inj (h.trans haEnum.symm))
          have hxlt' : enum x < n := by omega
          have hOldDisj : Disjoint (range (F.cap x.1 x.2).disc.disc.core) (range (F.cap y.1 y.2).disc.disc.core) :=
            hClrDone x y hxSrc hxlt' hsc
          by_cases hya : y = a
          · subst hya
            by_cases hxS : x ∈ S
            · exact (hF'_disj x hxS).symm
            · rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, hF'_keep x hxa hxS, Set.inter_comm]
              exact Set.disjoint_iff_inter_eq_empty.mp hOldDisj
          · rw [hF'_ne x hxa, hF'_ne y hya]; exact hOldDisj
      · intro c₁ c₂ hd0
        have hdF := hPresDisj c₁ c₂ hd0
        by_cases h1 : c₁ = a
        · subst h1
          by_cases h2 : c₂ = c₁
          · subst h2
            exfalso
            have hEmpty : range (F₀.cap c₂.1 c₂.2).disc.disc.core = ∅ :=
              Disjoint.eq_bot_of_self hd0
            exact Set.not_nonempty_empty (hEmpty ▸ range_nonempty _)
          · by_cases h2S : c₂ ∈ S
            · exact hF'_disj c₂ h2S
            · rw [Set.disjoint_iff_inter_eq_empty, hF'_keep c₂ h2 h2S]
              exact Set.disjoint_iff_inter_eq_empty.mp hdF
        · by_cases h2 : c₂ = a
          · subst h2
            by_cases h1S : c₁ ∈ S
            · exact (hF'_disj c₁ h1S).symm
            · rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, hF'_keep c₁ h1 h1S, Set.inter_comm]
              exact Set.disjoint_iff_inter_eq_empty.mp hdF
          · rw [hF'_ne c₁ h1, hF'_ne c₂ h2]; exact hdF
    · refine ⟨F, ⟨?_, ?_, ?_, hPresDisj⟩, fun _ _ => rfl⟩
      · intro c hc
        refine hUnt c ?_
        rcases hc with hcf | hge
        · exact Or.inl hcf
        · exact Or.inr (by omega)
      · intro c hcSrc hclt
        have hcn : enum c ≠ n := fun h => hex ⟨c, hcSrc, h⟩
        exact hHopDone c hcSrc (by omega)
      · intro x y hxSrc hxlt hsc
        have hxn : enum x ≠ n := fun h => hex ⟨x, hxSrc, h⟩
        exact hClrDone x y hxSrc (by omega) hsc
  -- Build the deterministic sequence `seq : ℕ → {F // Inv n F}` via `Nat.rec`
  let seq : ∀ n : ℕ, {F : P1BStep3GlobalCapFamily C1 M_max // Inv n F} :=
    Nat.rec ⟨F_init, hInv0⟩ fun n prev =>
      ⟨(hStep n prev.1 prev.2).choose, (hStep n prev.1 prev.2).choose_spec.1⟩
  have hseq_step : ∀ n c, (isSrc c = false ∨ enum c ≠ n) →
      (seq (n + 1)).1.cap c.1 c.2 = (seq n).1.cap c.1 c.2 := fun n c hc =>
    (hStep n (seq n).1 (seq n).2).choose_spec.2 c hc
  have hseq_stab_false : ∀ c, isSrc c = false → ∀ n, (seq n).1.cap c.1 c.2 = F₀.cap c.1 c.2 :=
    fun c hcf n => (seq n).2.1 c (Or.inl hcf)
  have hseq_stab_true : ∀ c n, enum c < n →
      (seq n).1.cap c.1 c.2 = (seq (enum c + 1)).1.cap c.1 c.2 := by
    intro c n hlt
    induction n with
    | zero => exact (Nat.not_lt_zero _ hlt).elim
    | succ k ih =>
      by_cases hEq : enum c = k
      · subst hEq; rfl
      · exact (hseq_step k c (Or.inr hEq)).trans (ih (by omega))
  -- Limit family: take step `enum c + 1`!
  let cap_lim : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t) :=
    fun k t => (seq (enum ⟨k, t⟩ + 1)).1.cap k t
  have hlim_eq : ∀ c n, enum c < n → cap_lim c.1 c.2 = (seq n).1.cap c.1 c.2 := fun c n hlt =>
    (hseq_stab_true c n hlt).symm
  let F_out : P1BStep3GlobalCapFamily C1 M_max := {
    cap := cap_lim
    open_own := fun k t => (seq (enum ⟨k, t⟩ + 1)).1.open_own k t
    foreign_base := fun k t => (seq (enum ⟨k, t⟩ + 1)).1.foreign_base k t
    obs_clear := fun k t => (seq (enum ⟨k, t⟩ + 1)).1.obs_clear k t
    hop := fun k t => (seq (enum ⟨k, t⟩ + 1)).1.hop k t
    transv := fun a b x y hne hEq => by
      let N := max (enum a) (enum b) + 1
      have ha : cap_lim a.1 a.2 = (seq N).1.cap a.1 a.2 := hlim_eq a N (by omega)
      have hb : cap_lim b.1 b.2 = (seq N).1.cap b.1 b.2 := hlim_eq b N (by omega)
      rw [ha, hb] at hEq ⊢
      exact (seq N).1.transv a b x y hne hEq
    fin_dp := fun a b => by
      let N := max (enum a) (enum b) + 1
      have ha : cap_lim a.1 a.2 = (seq N).1.cap a.1 a.2 := hlim_eq a N (by omega)
      have hb : cap_lim b.1 b.2 = (seq N).1.cap b.1 b.2 := hlim_eq b N (by omega)
      rw [ha, hb]
      exact (seq N).1.fin_dp a b
    no_triple := fun a b c x y z h12 h13 h23 hEq12 hEq13 => by
      let N := max (max (enum a) (enum b)) (enum c) + 1
      have ha : cap_lim a.1 a.2 = (seq N).1.cap a.1 a.2 := hlim_eq a N (by omega)
      have hb : cap_lim b.1 b.2 = (seq N).1.cap b.1 b.2 := hlim_eq b N (by omega)
      have hc : cap_lim c.1 c.2 = (seq N).1.cap c.1 c.2 := hlim_eq c N (by omega)
      rw [ha, hb] at hEq12; rw [ha, hc] at hEq13
      exact (seq N).1.no_triple a b c x y z h12 h13 h23 hEq12 hEq13
  }
  refine ⟨F_out, ?_, ?_, ?_, ?_⟩
  · intro c hcf
    exact hseq_stab_false c hcf (enum c + 1)
  · intro a haSrc
    exact (seq (enum a + 1)).2.2.1 a haSrc (Nat.lt_succ_self _)
  · intro a b hab haSrc hbTgt
    let N := max (enum a) (enum b) + 1
    have ha : F_out.cap a.1 a.2 = (seq N).1.cap a.1 a.2 := hlim_eq a N (by omega)
    have hb : F_out.cap b.1 b.2 = (seq N).1.cap b.1 b.2 := hlim_eq b N (by omega)
    rw [ha, hb]
    rcases hMode with hEqMode | hDisjMode
    · have hne : enum a ≠ enum b := fun h => hab (henum_inj h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (seq N).2.2.2.1 a b haSrc (by omega) ⟨hbTgt, fun _ => hlt⟩
      · have hbSrc : isSrc b = true := hEqMode ▸ hbTgt
        have haTgt : isTgt a = true := hEqMode ▸ haSrc
        exact ((seq N).2.2.2.1 b a hbSrc (by omega) ⟨haTgt, fun _ => hgt⟩).symm
    · exact (seq N).2.2.2.1 a b haSrc (by omega) ⟨hbTgt, fun h => (hDisjMode a ⟨haSrc, h ▸ haSrc⟩).elim⟩
  · intro c₁ c₂ hd0
    let N := max (enum c₁) (enum c₂) + 1
    have h1 : F_out.cap c₁.1 c₁.2 = (seq N).1.cap c₁.1 c₁.2 := hlim_eq c₁ N (by omega)
    have h2 : F_out.cap c₂.1 c₂.2 = (seq N).1.cap c₂.1 c₂.2 := hlim_eq c₂ N (by omega)
    rw [h1, h2]
    exact (seq N).2.2.2.2 c₁ c₂ hd0

/-- **Unified 3-Pass Mode-I Driver (`p1bStep3_unified_threePass_disks_of_clearOracle`)**:
Runs Pass 1 (`2 → 6`), Pass 2 (`2 + 6 + 6 = 14`), and Pass 3 (`14 → 42 ≤ 47`) from `S0.cap7_gp`
via `p1bStep3_unified_singlePass`, producing globally pairwise core-disjoint balanced Level-7 disks
at `m_rad = 42 ≤ 47` hops! -/
theorem p1bStep3_unified_threePass_disks_of_clearOracle
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (hOracle : P1BStep3AbstractClearOracle C1) :
    ∃ (F7 : ∀ k (t : (C1.T6 k).tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
      (m_rad : ℕ),
      m_rad ≤ 47 ∧
      (∀ k t (u : Euc2), ‖u‖ < 1 →
        (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (F7 k t).disc.disc.core) (C1.T6 l).baseCarrier) ∧
      (∀ k t, Disjoint (range (F7 k t).disc.disc.core) OG.obstacleWExt) ∧
      (∀ k, Pairwise fun t s : (C1.T6 k).tower.Terminal =>
        Disjoint (range (F7 k t).disc.disc.core) (range (F7 k s).disc.disc.core)) ∧
      (∀ k l, k ≠ l → ∀ (t : (C1.T6 k).tower.Terminal) (s : (C1.T6 l).tower.Terminal),
        Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core)) ∧
      (∀ k t, ∀ x ∈ range (F7 k t).disc.disc.core,
        P1BStep3SymEps1Chain r ε m_rad x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  let Idx := Σ k : OG.κ, (C1.T6 k).tower.Terminal
  let isPos : Idx → Bool := fun a => (S0.dec a.1).isPlusTerminal a.2
  let isNeg : Idx → Bool := fun a => !((S0.dec a.1).isPlusTerminal a.2)
  let F₀ : P1BStep3GlobalCapFamily C1 2 := p1bStep3_globalCapFamily_of_stage0 S0
  -- Pass 1: separate `(+)`-caps among themselves (`2 → 6` hops), leaving `(-)`-caps untouched (`≤ 2` hops)
  obtain ⟨F₁, hF₁_neg_eq, hF₁_pos_hop6, hF₁_pos_pw, _⟩ :=
    p1bStep3_unified_singlePass hOracle (M₀ := 2) (r_src := 2) (r_tgt := 2)
      (by omega) (by norm_num) F₀ isPos isPos (Or.inl rfl)
      (fun a _ => F₀.hop a.1 a.2) (fun b _ => F₀.hop b.1 b.2)
  -- Pass 2: clear `(-)`-caps (`≤ 2` hops) off `(+)`-caps (`≤ 6` hops) → `2 + 6 + 6 = 14` hops!
  obtain ⟨F₂, hF₂_pos_eq, hF₂_neg_hop14, hF₂_neg_disj_pos, hF₂_pres⟩ :=
    p1bStep3_unified_singlePass hOracle (M₀ := max 2 (2 + 2 * 2)) (r_src := 2) (r_tgt := 6)
      (by omega) (by norm_num) F₁ isNeg isPos
      (Or.inr fun c ⟨h1, h2⟩ => by simp [isNeg, isPos, h2] at h1)
      (fun a haNeg => by
        have haPos : isPos a = false := by simpa [isNeg] using haNeg
        rw [hF₁_neg_eq a haPos]; exact F₀.hop a.1 a.2)
      (fun b hbPos => hF₁_pos_hop6 b hbPos)
  -- Pass 3: separate `(-)`-caps (`≤ 14` hops) among themselves → `14 + 14 + 14 = 42 ≤ 47` hops!
  obtain ⟨F₃, _, _, hF₃_neg_pw, hF₃_pres⟩ :=
    p1bStep3_unified_singlePass hOracle (M₀ := max (max 2 (2 + 2 * 2)) (2 + 2 * 6))
      (r_src := 14) (r_tgt := 14) (by omega) (by norm_num) F₂ isNeg isNeg (Or.inl rfl)
      (fun a haNeg => hF₂_neg_hop14 a haNeg) (fun b hbNeg => hF₂_neg_hop14 b hbNeg)
  -- Check pairwise disjointness across ALL `a ≠ b : Idx`!
  have hAll_pw : ∀ a b : Idx, a ≠ b →
      Disjoint (range (F₃.cap a.1 a.2).disc.disc.core) (range (F₃.cap b.1 b.2).disc.disc.core) := by
    intro a b hab
    by_cases ha : isPos a = true
    · by_cases hb : isPos b = true
      · exact hF₃_pres a b (hF₂_pres a b (hF₁_pos_pw a b hab ha hb))
      · have hbf : isNeg b = true := by
          have : isPos b = false := Bool.eq_false_iff.mpr hb
          change !(isPos b) = true; rw [this]; rfl
        exact (hF₃_pres b a (hF₂_neg_disj_pos b a hab.symm hbf ha)).symm
    · have haf : isNeg a = true := by
        have : isPos a = false := Bool.eq_false_iff.mpr ha
        change !(isPos a) = true; rw [this]; rfl
      by_cases hb : isPos b = true
      · exact hF₃_pres a b (hF₂_neg_disj_pos a b hab haf hb)
      · have hbf : isNeg b = true := by
          have : isPos b = false := Bool.eq_false_iff.mpr hb
          change !(isPos b) = true; rw [this]; rfl
        exact hF₃_neg_pw a b hab haf hbf
  exact ⟨F₃.cap, 42, by omega, F₃.open_own,
    fun k t l hkl => F₃.foreign_base k t l hkl.symm,
    F₃.obs_clear,
    fun k t₁ t₂ hne => hAll_pw ⟨k, t₁⟩ ⟨k, t₂⟩ (fun h => hne (by cases h; rfl)),
    fun k l hkl t s => hAll_pw ⟨k, t⟩ ⟨l, s⟩ (fun h => hkl (congrArg Sigma.fst h)),
    fun k t x hx => p1bStep3_symEps1Chain_mono (by norm_num) (F₃.hop k t hx)⟩

/-- Direct separated-cores assembly from `p1bStep3_unified_threePass_disks_of_clearOracle`. -/
theorem p1bStep3_unified_threePass_of_clearOracle
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (S0 : P1BStep3Stage0Data C1)
    (hOracle : P1BStep3AbstractClearOracle C1) :
    Nonempty (P1BDirectSeparatedSevenLevelPreData D H5) ∧
    Nonempty (P1BDirectStep3SeparatedCores D H5) := by
  obtain ⟨F7, m_rad, hm_rad, hopen, hfor, hobs, hps, hpc, hhop⟩ :=
    p1bStep3_unified_threePass_disks_of_clearOracle C1 S0 hOracle
  exact p1bStep3_separatedCores_of_hopRad C1.T6 F7 hopen hfor hobs hps hpc hm_rad hhop

end AbstractUnified3PassDriver

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_capFamily_replace_single
#print axioms Poincare4DModern.Core.p1bStep3_unified_singlePass
#print axioms Poincare4DModern.Core.p1bStep3_unified_threePass_of_clearOracle
