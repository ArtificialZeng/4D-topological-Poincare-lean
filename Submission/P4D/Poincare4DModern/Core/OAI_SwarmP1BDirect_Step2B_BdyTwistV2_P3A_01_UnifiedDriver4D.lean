import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Countable Enumeration Driver (`P1BStep3Unified3PassDriver`)
(`OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_01_UnifiedDriver4D`)

Unconditionally proves **`P1BStep3Unified3PassDriver`** (landing at **`m_rad = 6 ≤ 47` hops**!)
via a 1-pass countable locally-finite enumeration of all terminals `Σ k, (C1.T6 k).tower.Terminal`:

1. Every original general-position cap `S0.cap7_gp k t` lies within `2` `< p1bEps1 ε` hops of
   `(C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt`.
2. Enumerating `Idx := Σ k, (C1.T6 k).tower.Terminal` via an injection `enc : Idx → ℕ`
   (`p1bStep3_t6_terminals_countable`), step `n` locates the unique `a₀` with `enc a₀ = n` (if any),
   finds the finitely many untouched caps `b` (`n < enc b`) intersecting `S0.cap7_gp a₀`, and clears
   `a₀` off them one-by-one via `P1BStep3ClearCapOffSideCapEngine` while protecting
   `K_prot := ⋃ a ∈ {a₀, b₀}ᶜ, range (F_n a).core` (`p1bStep3_unified_Kprot_of_lf_caps`) and
   preserving an open neighborhood `O_rem` around all remaining original intersections `X_keep`.
3. Because each cleared target `b₀` is untouched (`≤ 2` hops) and meets untouched `a₀` (`≤ 2` hops),
   every newly modified cap `a₀` stays inside the open `6`-hop ball (`2 + 2 + 2 = 6 ≤ 47` hops!).
4. After step `n`, cap `a₀` is never modified again; reading off `F7 k t := (state (enc ⟨k, t⟩ + 1)).F k t`
   immediately yields globally pairwise core-disjoint balanced Level-7 outlet disks at `m_rad = 6 ≤ 47`!

Exports:
- `p1bStep3V2_unified3PassDriver_uncond : P1BStep3Unified3PassDriver`
- `p1bStep3V2_step3Sub1_of_engine` (reduces `P1B-3A` to `P1BStep3ClearCapOffSideCapEngine` alone)
- `p1bStep3V2_step3_of_engine` (reduces `P1BDirectV2Step3` to `P1BStep3ClearCapOffSideCapEngine` alone)
- `p1bStep3V2_hP1B_v3_of_engine` (reduces frozen `Poincare4DModern.Core.hP1B_v3` to `P1BStep3ClearCapOffSideCapEngine` alone!)

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section UnifiedDriverHelpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] in
private lemma p3a_manifoldTransverseSign4D_congr_left
    (orient : SmoothOrientation4D M) {α₁ α₂ β : Euc2 → M} {x y : Euc2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  unfold manifoldTransverseSign4D
  rw [hα.eq_of_nhds]
  unfold transverseSign transverseDiffMap
  dsimp only
  rw [(hα.fun_comp _).fderiv_eq]

private lemma p3a_cap7_gp_hop2
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (t : (C1.T6 k).tower.Terminal) {x : M}
    (hx : x ∈ range (S0.cap7_gp k t).disc.disc.core) :
    P1BStep3SymEps1Chain r ε 2 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  let z₁ : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let y_bdy : M := (S0.cap7_gp k t).disc.disc.core (boundaryS1ToD2 z₁)
  have hx_fr : x ∈ range (S0.cap7_gp k t).disc.disc.framing :=
    (S0.cap7_gp k t).disc.disc.range_core_subset hx
  have hyb_fr : y_bdy ∈ range (S0.cap7_gp k t).disc.disc.framing :=
    (S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _)
  have h1 : P1BStep3SymEps1Chain r ε 1 x y_bdy :=
    p1bStep3_symEps1Chain_single
      (S0.cap7_small k t x hx_fr y_bdy hyb_fr)
      (S0.cap7_small k t y_bdy hyb_fr x hx_fr)
  have hyb_U : y_bdy ∈ H5.U k := by
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm z₁.1, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z₁.2], rfl⟩
    have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
      (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    have hp_euc : complexTwoToEuc4CLE_A8 p =
        handleToEuc4 (boundaryS1ToD2 z₁, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    rw [hp_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
    have hy_eq : y_bdy = (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) := hcol.symm
    rw [hy_eq]
    exact (C1.T6 k).image_sub
      ⟨_, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨p, hp_att, rfl⟩)), rfl⟩
  have h2 : P1BStep3SymEps1Chain r ε 1 y_bdy
      ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    p1bStep3_symEps1Chain_of_mem_H5U (C1.T6 k) hyb_U
  exact p1bStep3_symEps1Chain_trans h1 h2

private lemma p3a_hopRad_allTerminals_locallyFinite
    (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    {m : ℕ} (hm : 2 * m ≤ 99)
    (S : ∀ k, (T6' k).tower.Terminal → Set M)
    (hS : ∀ k t x, x ∈ S k t →
      P1BStep3SymEps1Chain r ε m x ((T6' k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    LocallyFinite (fun a : Σ k, (T6' k).tower.Terminal => S a.1 a.2) := by
  have hT := p1bStep3_hopRad_terminal_locallyFinite T6' (P_term := fun _ _ => True) hm
    (fun k t => S k t.1) (fun k t x hx => hS k t.1 x hx)
  intro x
  obtain ⟨U, hUx, hfin⟩ := hT x
  refine ⟨U, hUx, ?_⟩
  let f : (Σ k, (T6' k).tower.Terminal) → (Σ k, {t : (T6' k).tower.Terminal // True}) :=
    fun a => ⟨a.1, ⟨a.2, trivial⟩⟩
  have hf_inj : Injective f := fun a b h => by
    cases a with | mk k₁ t₁ =>
    cases b with | mk k₂ t₂ =>
    have hk : k₁ = k₂ := congrArg Sigma.fst h
    subst hk
    have ht : (⟨t₁, trivial⟩ : {t : (T6' k₁).tower.Terminal // True}) = ⟨t₂, trivial⟩ :=
      eq_of_heq (Sigma.mk.inj h).2
    exact congrArg (Sigma.mk k₁) (congrArg Subtype.val ht)
  exact (hfin.preimage hf_inj.injOn).subset fun _ ha => ha

section UpdateCap
open Classical

/-- Dependent single-entry update of a terminal-indexed cap family at `a₀`. -/
private def p3a_updateCap
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (F : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (a₀ : Σ k, (C1.T6 k).tower.Terminal)
    (C_new : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 a₀.1).tower.terminalBoundary a₀.2) (C1.T6 a₀.1).Φ
      ((C1.T6 a₀.1).D_o a₀.2) ((C1.T6 a₀.1).U_mod a₀.2))
    (k : OG.κ) (t : (C1.T6 k).tower.Terminal) :
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t) :=
  if h : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) = a₀ then
    by
      cases a₀ with | mk k₀ t₀ =>
      have hk : k = k₀ := congrArg Sigma.fst h
      subst hk
      have ht : t = t₀ := eq_of_heq (Sigma.mk.inj h).2
      subst ht
      exact C_new
  else F k t

private lemma p3a_updateCap_eq_self
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (F : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (a₀ : Σ k, (C1.T6 k).tower.Terminal)
    (C_new : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 a₀.1).tower.terminalBoundary a₀.2) (C1.T6 a₀.1).Φ
      ((C1.T6 a₀.1).D_o a₀.2) ((C1.T6 a₀.1).U_mod a₀.2)) :
    p3a_updateCap F a₀ C_new a₀.1 a₀.2 = C_new := by
  cases a₀ with | mk k₀ t₀ =>
  simp [p3a_updateCap]

private lemma p3a_updateCap_eq_of_ne
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (F : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (a₀ : Σ k, (C1.T6 k).tower.Terminal)
    (C_new : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 a₀.1).tower.terminalBoundary a₀.2) (C1.T6 a₀.1).Φ
      ((C1.T6 a₀.1).D_o a₀.2) ((C1.T6 a₀.1).U_mod a₀.2))
    {k : OG.κ} {t : (C1.T6 k).tower.Terminal}
    (hne : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ a₀) :
    p3a_updateCap F a₀ C_new k t = F k t := by
  simp [p3a_updateCap, hne]

end UpdateCap

/-- Finite list-induction step clearing one cap `a₀` off a finite nodup list `rem` of untouched
original `S0.cap7_gp` caps while keeping all caps in `F_base` (`≠ a₀`) fixed, preserving `≤ 6` hops,
preserving disjointness from all `b ∉ rem`, and preserving an open neighborhood `O_rem` of all
remaining original intersections `range (S0.cap7_gp a₀).core ∩ ⋃ b ∈ rem, range (S0.cap7_gp b).core`. -/
private lemma p3a_clear_one_cap_against_list
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (F_base : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t))
    (hF_open : ∀ k t (u : Euc2), ‖u‖ < 1 →
      (F_base k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier)
    (hF_foreign : ∀ k t m, m ≠ k → Disjoint (range (F_base k t).disc.disc.core) (C1.T6 m).baseCarrier)
    (hF_lf : LocallyFinite (fun a : Σ k, (C1.T6 k).tower.Terminal =>
      range (F_base a.1 a.2).disc.disc.core))
    (a₀ : Σ k, (C1.T6 k).tower.Terminal)
    (rem : List (Σ k, (C1.T6 k).tower.Terminal))
    (hNodup : rem.Nodup)
    (hRem_ne : ∀ b ∈ rem, b ≠ a₀)
    (hRem_orig : ∀ b ∈ rem, F_base b.1 b.2 = S0.cap7_gp b.1 b.2)
    (hRem_meet : ∀ b ∈ rem,
      (range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩ range (S0.cap7_gp b.1 b.2).disc.disc.core).Nonempty)
    (hBase_vs_rem : ∀ b ∈ rem, ∀ a : Σ k, (C1.T6 k).tower.Terminal, a ≠ a₀ → a ≠ b →
      Disjoint (range (F_base a.1 a.2).disc.disc.core) (range (S0.cap7_gp b.1 b.2).disc.disc.core) ∨
      F_base a.1 a.2 = S0.cap7_gp a.1 a.2)
    (C_cur : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 a₀.1).tower.terminalBoundary a₀.2) (C1.T6 a₀.1).Φ
      ((C1.T6 a₀.1).D_o a₀.2) ((C1.T6 a₀.1).U_mod a₀.2))
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      C_cur.disc.disc.core p.1 = C_cur.disc.disc.core p.2}.Finite)
    (hC_open : ∀ u : Euc2, ‖u‖ < 1 →
      C_cur.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 a₀.1).baseCarrier)
    (hC_foreign : ∀ m, m ≠ a₀.1 → Disjoint (range C_cur.disc.disc.core) (C1.T6 m).baseCarrier)
    (hC_obs : Disjoint (range C_cur.disc.disc.core) OG.obstacleWExt)
    (hC_hop6 : ∀ x ∈ range C_cur.disc.disc.core,
      P1BStep3SymEps1Chain r ε 6 x ((C1.T6 a₀.1).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hC_disj_off : ∀ b : Σ k, (C1.T6 k).tower.Terminal, b ≠ a₀ → b ∉ rem →
      Disjoint (range C_cur.disc.disc.core) (range (F_base b.1 b.2).disc.disc.core))
    (hC_inter_rem : ∀ b ∈ rem,
      range C_cur.disc.disc.core ∩ range (S0.cap7_gp b.1 b.2).disc.disc.core =
        range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩ range (S0.cap7_gp b.1 b.2).disc.disc.core)
    (O_rem : Set M)
    (hO_open : IsOpen O_rem)
    (hO_sub : range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩
      (⋃ b ∈ rem, range (S0.cap7_gp b.1 b.2).disc.disc.core) ⊆ O_rem)
    (hO_eq : ∀ u : ClosedD2,
      ((S0.cap7_gp a₀.1 a₀.2).disc.disc.core u ∈ O_rem ∨ C_cur.disc.disc.core u ∈ O_rem) →
      C_cur.disc.disc.core u = (S0.cap7_gp a₀.1 a₀.2).disc.disc.core u)
    (hO_ev : ∀ u : ClosedD2, (S0.cap7_gp a₀.1 a₀.2).disc.disc.core u ∈ O_rem →
      discCoreMap4D C_cur.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (S0.cap7_gp a₀.1 a₀.2).disc.disc) :
    ∃ C_fin : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 a₀.1).tower.terminalBoundary a₀.2) (C1.T6 a₀.1).Φ
        ((C1.T6 a₀.1).D_o a₀.2) ((C1.T6 a₀.1).U_mod a₀.2),
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        C_fin.disc.disc.core p.1 = C_fin.disc.disc.core p.2}.Finite ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        C_fin.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 a₀.1).baseCarrier) ∧
      (∀ m, m ≠ a₀.1 → Disjoint (range C_fin.disc.disc.core) (C1.T6 m).baseCarrier) ∧
      Disjoint (range C_fin.disc.disc.core) OG.obstacleWExt ∧
      (∀ x ∈ range C_fin.disc.disc.core,
        P1BStep3SymEps1Chain r ε 6 x ((C1.T6 a₀.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      (∀ b : Σ k, (C1.T6 k).tower.Terminal, b ≠ a₀ →
        Disjoint (range C_fin.disc.disc.core) (range (F_base b.1 b.2).disc.disc.core)) := by
  classical
  induction rem generalizing C_cur O_rem with
  | nil =>
    exact ⟨C_cur, hC_fin, hC_open, hC_foreign, hC_obs, hC_hop6,
      fun b hne => hC_disj_off b hne List.not_mem_nil⟩
  | cons b₀ rest ih =>
    have hb₀_mem : b₀ ∈ b₀ :: rest := List.mem_cons_self
    have hb₀_not_rest : b₀ ∉ rest := (List.nodup_cons.mp hNodup).1
    have hRest_nodup : rest.Nodup := (List.nodup_cons.mp hNodup).2
    have hb₀_ne : b₀ ≠ a₀ := hRem_ne b₀ hb₀_mem
    have hRest_sub : ∀ b ∈ rest, b ∈ b₀ :: rest := fun _ hb => List.mem_cons_of_mem _ hb
    let G := S0.cap7_gp b₀.1 b₀.2
    have hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite :=
      (S0.cap7_fin b₀ b₀).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (Prod.mk.inj h).2, hEq⟩
    have hG_open : ∀ u : Euc2, ‖u‖ < 1 →
        G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 b₀.1).baseCarrier := fun u hu =>
      Set.disjoint_left.mp (S0.cap7_open_base b₀.1 b₀.2 b₀.1)
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr hu, (G.disc.disc.extMap_eq _).symm⟩
    have hG_foreign : ∀ m, m ≠ b₀.1 → Disjoint (range G.disc.disc.core) (C1.T6 m).baseCarrier :=
      fun m hm => (S0.cap7_foreign_base b₀.1 b₀.2 m hm.symm).mono_left G.disc.disc.range_core_subset
    have hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt :=
      (S0.cap7_obs b₀.1 b₀.2).mono_left G.disc.disc.range_core_subset
    -- Pairwise crossings `C_cur ∩ G` agree identically with `S0.cap7_gp a₀ ∩ G` inside `O_rem`:
    have hHit_O : ∀ x y : ClosedD2, C_cur.disc.disc.core x = G.disc.disc.core y →
        C_cur.disc.disc.core x ∈ O_rem ∧
        C_cur.disc.disc.core x = (S0.cap7_gp a₀.1 a₀.2).disc.disc.core x ∧
        (S0.cap7_gp a₀.1 a₀.2).disc.disc.core x = G.disc.disc.core y := by
      intro x y hEq
      have hmem_orig : C_cur.disc.disc.core x ∈
          range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩ range G.disc.disc.core := by
        rw [← hC_inter_rem b₀ hb₀_mem]
        exact ⟨mem_range_self x, ⟨y, hEq.symm⟩⟩
      have hxO : C_cur.disc.disc.core x ∈ O_rem :=
        hO_sub ⟨hmem_orig.1, mem_iUnion₂.mpr ⟨b₀, hb₀_mem, hmem_orig.2⟩⟩
      have hceq : C_cur.disc.disc.core x = (S0.cap7_gp a₀.1 a₀.2).disc.disc.core x :=
        hO_eq x (Or.inr hxO)
      exact ⟨hxO, hceq, hceq.symm.trans hEq⟩
    have hCG_fin : {p : ClosedD2 × ClosedD2 | C_cur.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite :=
      (S0.cap7_fin a₀ b₀).subset fun p hp =>
        ⟨fun h => hb₀_ne (Prod.mk.inj h).1.symm, (hHit_O p.1 p.2 hp).2.2⟩
    have hCG_transv : ∀ x y : ClosedD2, C_cur.disc.disc.core x = G.disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient
          (discCoreMap4D C_cur.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0 := by
      intro x y hEq
      obtain ⟨hxO, hceq, hOrig⟩ := hHit_O x y hEq
      have htr := S0.cap7_transv a₀ b₀ x y (fun h => hb₀_ne (Prod.mk.inj h).1.symm) hOrig
      refine ⟨htr.1, htr.2.1, ?_⟩
      rw [p3a_manifoldTransverseSign4D_congr_left P.orient (hO_ev x (hceq ▸ hxO))]
      exact htr.2.2.1
    have hCG_simple_C : ∀ x y : ClosedD2, C_cur.disc.disc.core x = G.disc.disc.core y →
        ∀ v : ClosedD2, C_cur.disc.disc.core v = C_cur.disc.disc.core x → v = x := by
      intro x y hEq v hv
      obtain ⟨hxO, hceq, hOrig⟩ := hHit_O x y hEq
      have hv_orig : C_cur.disc.disc.core v = (S0.cap7_gp a₀.1 a₀.2).disc.disc.core v :=
        hO_eq v (Or.inr (hv ▸ hxO))
      by_contra hvne
      have h3 := S0.cap7_nt a₀ b₀ a₀ x y v
        (fun h => hb₀_ne (Prod.mk.inj h).1.symm)
        (fun h => hvne (Prod.mk.inj h).2.symm)
        (fun h => hb₀_ne (Prod.mk.inj h).1)
        hOrig
      exact h3 (hceq.symm.trans (hv.symm.trans hv_orig))
    have hCG_simple_G : ∀ x y : ClosedD2, C_cur.disc.disc.core x = G.disc.disc.core y →
        ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y := by
      intro x y hEq w hw
      obtain ⟨_, _, hOrig⟩ := hHit_O x y hEq
      by_contra hwne
      have h3 := S0.cap7_nt a₀ b₀ b₀ x y w
        (fun h => hb₀_ne (Prod.mk.inj h).1.symm)
        (fun h => hb₀_ne (Prod.mk.inj h).1.symm)
        (fun h => hwne (Prod.mk.inj h).2.symm)
        hOrig
      exact h3 (hOrig.trans hw.symm)
    -- Open 6-hop room around `anchor a₀.1` containing both `range G.core` and `H5.U b₀.1`:
    let Ω_room : Set M :=
      {x : M | P1BStep3SymEps1Chain r ε 6 x ((C1.T6 a₀.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
    have hΩ_open : IsOpen Ω_room :=
      p1bStep3_symEps1Chain_isOpen_left P.continuous_r (by omega) _
    obtain ⟨x_hit, hx_a₀, hx_b₀⟩ := hRem_meet b₀ hb₀_mem
    have hxa₀ : P1BStep3SymEps1Chain r ε 2 x_hit
        ((C1.T6 a₀.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
      p3a_cap7_gp_hop2 S0 a₀.1 a₀.2 hx_a₀
    have hxb₀ : P1BStep3SymEps1Chain r ε 2 x_hit
        ((C1.T6 b₀.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
      p3a_cap7_gp_hop2 S0 b₀.1 b₀.2 hx_b₀
    have hG_Ω : range G.disc.disc.core ⊆ Ω_room := fun y hy =>
      p1bStep3_symEps1Chain_jump hxa₀ hxb₀ (p3a_cap7_gp_hop2 S0 b₀.1 b₀.2 hy)
    have hU_Ω : H5.U b₀.1 ⊆ Ω_room := fun y hy =>
      p1bStep3_symEps1Chain_mono (by omega : 1 + 2 + 2 ≤ 6)
        (p1bStep3_symEps1Chain_jump hxa₀ hxb₀ (p1bStep3_symEps1Chain_of_mem_H5U (C1.T6 b₀.1) hy))
    -- Protected obstacle `K_prot := ⋃ a ∈ {a₀, b₀}ᶜ, range (F_base a).core`:
    let S_prot : Set (Σ k, (C1.T6 k).tower.Terminal) := ({a₀, b₀} : Set _)ᶜ
    have hb₀_notS : b₀ ∉ S_prot := fun h => h (Or.inr rfl)
    let K_prot : Set M := ⋃ a ∈ S_prot, range (F_base a.1 a.2).disc.disc.core
    obtain ⟨hK_cl, hK_base, hK_real_all⟩ :=
      p1bStep3_unified_Kprot_of_lf_caps S0.dec F_base hF_open hF_foreign hF_lf S_prot hb₀_notS
    have hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hG_cpt : IsCompact (range G.disc.disc.core) := isCompact_range G.disc.disc.core.continuous
      let J : Set (Σ k, (C1.T6 k).tower.Terminal) :=
        {a | (range (F_base a.1 a.2).disc.disc.core ∩ range G.disc.disc.core).Nonempty}
      have hJ_fin : J.Finite := hF_lf.finite_nonempty_inter_compact hG_cpt
      have hsub : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot} ⊆
          ⋃ a ∈ J ∩ S_prot, {u : ClosedD2 | G.disc.disc.core u ∈ range (F_base a.1 a.2).disc.disc.core} := by
        intro u hu
        rcases mem_iUnion₂.mp hu with ⟨a, haS, hua⟩
        exact mem_biUnion ⟨⟨G.disc.disc.core u, hua, mem_range_self u⟩, haS⟩ hua
      refine ((hJ_fin.subset inter_subset_left).biUnion fun a ha => ?_).subset hsub
      have ha_ne_a₀ : a ≠ a₀ := fun h => ha.2 (Or.inl h)
      have ha_ne_b₀ : a ≠ b₀ := fun h => ha.2 (Or.inr h)
      have hEq_orig : F_base a.1 a.2 = S0.cap7_gp a.1 a.2 := by
        rcases hBase_vs_rem b₀ hb₀_mem a ha_ne_a₀ ha_ne_b₀ with hdisj | hEq
        · exfalso; rcases ha.1 with ⟨y, hy1, hy2⟩
          exact Set.disjoint_left.mp hdisj hy1 hy2
        · exact hEq
      rw [hEq_orig]
      refine ((S0.cap7_fin b₀ a).image Prod.fst).subset ?_
      rintro u ⟨v, hv⟩
      exact ⟨(u, v), ⟨fun h => ha_ne_b₀ (Prod.mk.inj h).1.symm, hv.symm⟩, rfl⟩
    have hK_disj_CG : Disjoint (range C_cur.disc.disc.core ∩ range G.disc.disc.core) K_prot := by
      rw [hC_inter_rem b₀ hb₀_mem, Set.disjoint_left]
      rintro y ⟨⟨x, hx⟩, ⟨z, hz⟩⟩ hyK
      rcases mem_iUnion₂.mp hyK with ⟨a, haS, ⟨w, hw⟩⟩
      have ha_ne_a₀ : a ≠ a₀ := fun h => haS (Or.inl h)
      have ha_ne_b₀ : a ≠ b₀ := fun h => haS (Or.inr h)
      have hEq_orig : F_base a.1 a.2 = S0.cap7_gp a.1 a.2 := by
        rcases hBase_vs_rem b₀ hb₀_mem a ha_ne_a₀ ha_ne_b₀ with hdisj | hEq
        · exact (Set.disjoint_left.mp hdisj ⟨w, hw⟩ ⟨z, hz⟩).elim
        · exact hEq
      rw [hEq_orig] at hw
      exact S0.cap7_nt a₀ b₀ a x z w
        (fun h => hb₀_ne (Prod.mk.inj h).1.symm)
        (fun h => ha_ne_a₀ (Prod.mk.inj h).1.symm)
        (fun h => ha_ne_b₀ (Prod.mk.inj h).1.symm)
        (hx.trans hz.symm) (hx.trans hw.symm)
    -- Remaining crossings `X_keep` for `rest`:
    let X_keep : Set M :=
      range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩ ⋃ b ∈ rest, range (S0.cap7_gp b.1 b.2).disc.disc.core
    have hX_fin : X_keep.Finite := by
      have hEq : X_keep = ⋃ b ∈ rest,
          (range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩ range (S0.cap7_gp b.1 b.2).disc.disc.core) := by
        ext y; simp [X_keep]
      rw [hEq]
      refine rest.finite_toSet.biUnion fun b hb => ?_
      refine ((S0.cap7_fin a₀ b).image fun p => (S0.cap7_gp a₀.1 a₀.2).disc.disc.core p.1).subset ?_
      rintro y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      exact ⟨(u, v), ⟨fun h => hRem_ne b (hRest_sub b hb) (Prod.mk.inj h).1.symm, hu.trans hv.symm⟩, hu⟩
    have hX_disj_G : Disjoint X_keep (range G.disc.disc.core) := by
      rw [Set.disjoint_left]
      rintro y ⟨⟨u, hu⟩, hyR⟩ ⟨v, hv⟩
      rcases mem_iUnion₂.mp hyR with ⟨b, hb, ⟨w, hw⟩⟩
      have hb_ne_b₀ : b ≠ b₀ := fun h => hb₀_not_rest (h ▸ hb)
      exact S0.cap7_nt a₀ b₀ b u v w
        (fun h => hb₀_ne (Prod.mk.inj h).1.symm)
        (fun h => hRem_ne b (hRest_sub b hb) (Prod.mk.inj h).1.symm)
        (fun h => hb_ne_b₀ (Prod.mk.inj h).1.symm)
        (hu.trans hv.symm) (hu.trans hw.symm)
    have hX_disj_base : Disjoint X_keep (C1.T6 b₀.1).baseCarrier := by
      rw [Set.disjoint_left]
      rintro y ⟨⟨u, hu⟩, hyR⟩ hyB
      rcases mem_iUnion₂.mp hyR with ⟨b, hb, ⟨v, hv⟩⟩
      have htr := S0.cap7_transv a₀ b u v
        (fun h => hRem_ne b (hRest_sub b hb) (Prod.mk.inj h).1.symm) (hu.trans hv.symm)
      exact Set.disjoint_left.mp (S0.cap7_open_base a₀.1 a₀.2 b₀.1)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr htr.1, hu⟩ hyB
    -- Invoke `hEng`!
    obtain ⟨C_next, O_X, hNext_disj_G, hNext_fin, hNext_open, hNext_foreign, hNext_obs,
        hNext_sub, hNext_Kprot, _, hOX_open, hX_OX, hOX_eq, hOX_ev⟩ :=
      hEng ε P OG D H5 C1 hCol S0.dec C_cur hC_fin hC_open hC_foreign hC_obs G
        hb₀_ne.symm hG_fin hG_open hG_foreign hG_obs
        hCG_fin hCG_transv hCG_simple_C hCG_simple_G
        hΩ_open hG_Ω hU_Ω hK_cl hK_base (hK_real_all _ _) hK_G_fin hK_disj_CG
        hX_fin hX_disj_G hX_disj_base
    have hNext_hop6 : ∀ x ∈ range C_next.disc.disc.core,
        P1BStep3SymEps1Chain r ε 6 x ((C1.T6 a₀.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
      intro x hx
      rcases hNext_sub hx with hxC | hxΩ
      · exact hC_hop6 x hxC
      · exact hxΩ.1
    have hNext_inter_S : ∀ b : Σ k, (C1.T6 k).tower.Terminal, b ≠ a₀ → b ≠ b₀ →
        range C_next.disc.disc.core ∩ range (F_base b.1 b.2).disc.disc.core =
          range C_cur.disc.disc.core ∩ range (F_base b.1 b.2).disc.disc.core := by
      intro b hba hbb
      have hsubK : range (F_base b.1 b.2).disc.disc.core ⊆ K_prot :=
        subset_biUnion_of_mem (u := fun a => range (F_base a.1 a.2).disc.disc.core)
          (show b ∈ S_prot by rintro (rfl | rfl) <;> contradiction)
      calc range C_next.disc.disc.core ∩ range (F_base b.1 b.2).disc.disc.core
          = (range C_next.disc.disc.core ∩ K_prot) ∩ range (F_base b.1 b.2).disc.disc.core := by
            rw [inter_assoc, inter_eq_right.mpr hsubK]
        _ = (range C_cur.disc.disc.core ∩ K_prot) ∩ range (F_base b.1 b.2).disc.disc.core := by
            rw [hNext_Kprot]
        _ = range C_cur.disc.disc.core ∩ range (F_base b.1 b.2).disc.disc.core := by
            rw [inter_assoc, inter_eq_right.mpr hsubK]
    have hNext_disj_off : ∀ b : Σ k, (C1.T6 k).tower.Terminal, b ≠ a₀ → b ∉ rest →
        Disjoint (range C_next.disc.disc.core) (range (F_base b.1 b.2).disc.disc.core) := by
      intro b hba hb_nrest
      by_cases hbb : b = b₀
      · subst hbb
        rw [hRem_orig b hb₀_mem]
        exact hNext_disj_G
      · rw [Set.disjoint_iff_inter_eq_empty, hNext_inter_S b hba hbb, ← Set.disjoint_iff_inter_eq_empty]
        exact hC_disj_off b hba (fun hm => by rcases List.mem_cons.mp hm with rfl | hr; exact hbb rfl; exact hb_nrest hr)
    have hNext_inter_rest : ∀ b ∈ rest,
        range C_next.disc.disc.core ∩ range (S0.cap7_gp b.1 b.2).disc.disc.core =
          range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩ range (S0.cap7_gp b.1 b.2).disc.disc.core := by
      intro b hb
      have hba : b ≠ a₀ := hRem_ne b (hRest_sub b hb)
      have hbb : b ≠ b₀ := fun h => hb₀_not_rest (h ▸ hb)
      rw [← hRem_orig b (hRest_sub b hb), hNext_inter_S b hba hbb, hRem_orig b (hRest_sub b hb)]
      exact hC_inter_rem b (hRest_sub b hb)
    refine ih hRest_nodup (fun b hb => hRem_ne b (hRest_sub b hb))
      (fun b hb => hRem_orig b (hRest_sub b hb)) (fun b hb => hRem_meet b (hRest_sub b hb))
      (fun b hb => hBase_vs_rem b (hRest_sub b hb))
      C_next hNext_fin hNext_open hNext_foreign hNext_obs hNext_hop6
      hNext_disj_off hNext_inter_rest (O_rem ∩ O_X) (hO_open.inter hOX_open)
      (subset_inter (fun y ⟨h1, h2⟩ => hO_sub ⟨h1, by
          rcases mem_iUnion₂.mp h2 with ⟨b, hb, hyb⟩
          exact mem_iUnion₂.mpr ⟨b, hRest_sub b hb, hyb⟩⟩) hX_OX)
      (fun u hu => by
        rcases hu with ⟨huO, huX⟩ | ⟨huO, huX⟩
        · have h1 := hO_eq u (Or.inl huO)
          exact (hOX_eq u (Or.inl (h1.symm ▸ huX))).trans h1
        · have h1 := hOX_eq u (Or.inr huX)
          exact h1.trans (hO_eq u (Or.inr (h1 ▸ huO))))
      (fun u ⟨huO, huX⟩ => by
        have h1 := hO_eq u (Or.inl huO)
        exact (hOX_ev u (h1.symm ▸ huX)).trans (hO_ev u huO))

/-- Step-`n` inductive state of the 1-pass countable enumeration driver. -/
private structure P3ADriverState
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5} (S0 : P1BStep3Stage0Data C1)
    (enc : (Σ k, (C1.T6 k).tower.Terminal) → ℕ) (n : ℕ) where
  F : ∀ k (t : (C1.T6 k).tower.Terminal),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t)
  hUntouched : ∀ a : Σ k, (C1.T6 k).tower.Terminal, n ≤ enc a → F a.1 a.2 = S0.cap7_gp a.1 a.2
  hFin : ∀ a : Σ k, (C1.T6 k).tower.Terminal,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (F a.1 a.2).disc.disc.core p.1 = (F a.1 a.2).disc.disc.core p.2}.Finite
  hOpen : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (C1.T6 k).baseCarrier
  hForeign : ∀ k t m, m ≠ k → Disjoint (range (F k t).disc.disc.core) (C1.T6 m).baseCarrier
  hObs : ∀ k t, Disjoint (range (F k t).disc.disc.core) OG.obstacleWExt
  hHop6 : ∀ k t, ∀ x ∈ range (F k t).disc.disc.core,
    P1BStep3SymEps1Chain r ε 6 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)
  hDisjDone : ∀ a b : Σ k, (C1.T6 k).tower.Terminal, enc a < n → a ≠ b →
    Disjoint (range (F a.1 a.2).disc.disc.core) (range (F b.1 b.2).disc.disc.core)

private def p3a_driverStep
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    {enc : (Σ k, (C1.T6 k).tower.Terminal) → ℕ} (henc : Injective enc)
    (n : ℕ) (st : P3ADriverState S0 enc n) :
    { st' : P3ADriverState S0 enc (n + 1) //
      ∀ a : Σ k, (C1.T6 k).tower.Terminal, enc a ≠ n → st'.F a.1 a.2 = st.F a.1 a.2 } := by
  classical
  by_cases hex : ∃ a₀ : Σ k, (C1.T6 k).tower.Terminal, enc a₀ = n
  · let a₀ := Classical.choose hex
    have ha₀_enc : enc a₀ = n := Classical.choose_spec hex
    have ha₀_uniq : ∀ a, enc a = n → a = a₀ := fun a ha => henc (ha.trans ha₀_enc.symm)
    have hF_lf : LocallyFinite (fun a : Σ k, (C1.T6 k).tower.Terminal =>
        range (st.F a.1 a.2).disc.disc.core) :=
      p3a_hopRad_allTerminals_locallyFinite C1.T6 (m := 6) (by omega)
        (fun k t => range (st.F k t).disc.disc.core) st.hHop6
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let T_meet : Set (Σ k, (C1.T6 k).tower.Terminal) :=
      {b | n < enc b ∧
        (range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core ∩
          range (S0.cap7_gp b.1 b.2).disc.disc.core).Nonempty}
    have hT_fin : T_meet.Finite := by
      have hS0_lf : LocallyFinite (fun a : Σ k, (C1.T6 k).tower.Terminal =>
          range (S0.cap7_gp a.1 a.2).disc.disc.core) :=
        p3a_hopRad_allTerminals_locallyFinite C1.T6 (m := 2) (by omega)
          (fun k t => range (S0.cap7_gp k t).disc.disc.core)
          (fun k t _ hx => p3a_cap7_gp_hop2 S0 k t hx)
      have hK_cpt : IsCompact (range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core) :=
        isCompact_range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core.continuous
      exact (hS0_lf.finite_nonempty_inter_compact hK_cpt).subset fun b ⟨_, ⟨y, hy1, hy2⟩⟩ => ⟨y, hy2, hy1⟩
    let rem : List (Σ k, (C1.T6 k).tower.Terminal) := hT_fin.toFinset.toList
    have hrem_mem : ∀ b, b ∈ rem ↔ b ∈ T_meet := fun b => by
      simp [rem, Set.Finite.mem_toFinset]
    have hC0_eq : st.F a₀.1 a₀.2 = S0.cap7_gp a₀.1 a₀.2 := st.hUntouched a₀ (le_of_eq ha₀_enc.symm)
    have hC_disj_off : ∀ b : Σ k, (C1.T6 k).tower.Terminal, b ≠ a₀ → b ∉ rem →
        Disjoint (range (S0.cap7_gp a₀.1 a₀.2).disc.disc.core) (range (st.F b.1 b.2).disc.disc.core) := by
      intro b hba hb_nrem
      by_cases hlt : enc b < n
      · rw [← hC0_eq]; exact (st.hDisjDone b a₀ hlt hba).symm
      · have hgt : n < enc b := lt_of_le_of_ne (not_lt.mp hlt) fun h => hba (ha₀_uniq b h.symm)
        rw [st.hUntouched b hgt.le]
        rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
        intro hne
        exact hb_nrem ((hrem_mem b).mpr ⟨hgt, hne⟩)
    have hBase_vs_rem : ∀ b ∈ rem, ∀ a : Σ k, (C1.T6 k).tower.Terminal, a ≠ a₀ → a ≠ b →
        Disjoint (range (st.F a.1 a.2).disc.disc.core) (range (S0.cap7_gp b.1 b.2).disc.disc.core) ∨
        st.F a.1 a.2 = S0.cap7_gp a.1 a.2 := by
      intro b hb a ha_ne_a₀ ha_ne_b
      have hb_gt : n < enc b := ((hrem_mem b).mp hb).1
      by_cases hlt : enc a < n
      · left
        have hFb : st.F b.1 b.2 = S0.cap7_gp b.1 b.2 := st.hUntouched b hb_gt.le
        rw [← hFb]; exact st.hDisjDone a b hlt ha_ne_b
      · right; exact st.hUntouched a (not_lt.mp hlt)
    have hEx := p3a_clear_one_cap_against_list hEng hCol S0 st.F st.hOpen st.hForeign hF_lf
      a₀ rem (Finset.nodup_toList _)
      (fun b hb h => by have := ((hrem_mem b).mp hb).1; rw [h, ha₀_enc] at this; exact lt_irrefl _ this)
      (fun b hb => st.hUntouched b ((hrem_mem b).mp hb).1.le)
      (fun b hb => ((hrem_mem b).mp hb).2)
      hBase_vs_rem
      (S0.cap7_gp a₀.1 a₀.2)
      (hC0_eq ▸ st.hFin a₀) (hC0_eq ▸ st.hOpen a₀.1 a₀.2)
      (hC0_eq ▸ st.hForeign a₀.1 a₀.2) (hC0_eq ▸ st.hObs a₀.1 a₀.2)
      (hC0_eq ▸ st.hHop6 a₀.1 a₀.2)
      hC_disj_off (fun _ _ => rfl) Set.univ isOpen_univ (subset_univ _)
      (fun _ _ => rfl) (fun _ _ => EventuallyEq.rfl)
    let C_fin := Classical.choose hEx
    have hCf := Classical.choose_spec hEx
    let F' := p3a_updateCap st.F a₀ C_fin
    have hF'_ne_pt : ∀ {k t}, (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) ≠ a₀ → F' k t = st.F k t :=
      fun h => p3a_updateCap_eq_of_ne st.F a₀ C_fin h
    have hF'_ne_a : ∀ {a : Σ k, (C1.T6 k).tower.Terminal}, a ≠ a₀ → F' a.1 a.2 = st.F a.1 a.2 :=
      fun h => p3a_updateCap_eq_of_ne st.F a₀ C_fin h
    have hF'_ne : ∀ a : Σ k, (C1.T6 k).tower.Terminal, enc a ≠ n → F' a.1 a.2 = st.F a.1 a.2 :=
      fun a ha => hF'_ne_a (fun h => ha (by rw [h, ha₀_enc]))
    have hF'_eq : F' a₀.1 a₀.2 = C_fin := p3a_updateCap_eq_self st.F a₀ C_fin
    refine ⟨{
      F := F'
      hUntouched := fun a ha => by
        rw [hF'_ne a (by omega)]
        exact st.hUntouched a (by omega)
      hFin := fun a => by
        by_cases ha : a = a₀
        · subst ha; rw [hF'_eq]; exact hCf.1
        · rw [hF'_ne_a ha]; exact st.hFin a
      hOpen := fun k t u hu => by
        by_cases ha : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) = a₀
        · have hk : k = a₀.1 := congrArg Sigma.fst ha
          subst hk
          have ht : t = a₀.2 := eq_of_heq (Sigma.mk.inj (ha.trans (Sigma.eta a₀).symm)).2
          subst ht
          rw [hF'_eq]; exact hCf.2.1 u hu
        · rw [hF'_ne_pt ha]; exact st.hOpen k t u hu
      hForeign := fun k t m hm => by
        by_cases ha : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) = a₀
        · have hk : k = a₀.1 := congrArg Sigma.fst ha
          subst hk
          have ht : t = a₀.2 := eq_of_heq (Sigma.mk.inj (ha.trans (Sigma.eta a₀).symm)).2
          subst ht
          rw [hF'_eq]; exact hCf.2.2.1 m hm
        · rw [hF'_ne_pt ha]; exact st.hForeign k t m hm
      hObs := fun k t => by
        by_cases ha : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) = a₀
        · have hk : k = a₀.1 := congrArg Sigma.fst ha
          subst hk
          have ht : t = a₀.2 := eq_of_heq (Sigma.mk.inj (ha.trans (Sigma.eta a₀).symm)).2
          subst ht
          rw [hF'_eq]; exact hCf.2.2.2.1
        · rw [hF'_ne_pt ha]; exact st.hObs k t
      hHop6 := fun k t x hx => by
        by_cases ha : (⟨k, t⟩ : Σ m, (C1.T6 m).tower.Terminal) = a₀
        · have hk : k = a₀.1 := congrArg Sigma.fst ha
          subst hk
          have ht : t = a₀.2 := eq_of_heq (Sigma.mk.inj (ha.trans (Sigma.eta a₀).symm)).2
          subst ht
          rw [hF'_eq] at hx; exact hCf.2.2.2.2.1 x hx
        · rw [hF'_ne_pt ha] at hx; exact st.hHop6 k t x hx
      hDisjDone := fun a b ha_lt hab => by
        by_cases ha : a = a₀
        · subst ha
          rw [hF'_eq, hF'_ne_a hab.symm]
          exact hCf.2.2.2.2.2 b hab.symm
        · have ha_lt_n : enc a < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp ha_lt) (fun h => ha (ha₀_uniq a h))
          rw [hF'_ne_a ha]
          by_cases hb : b = a₀
          · subst hb; rw [hF'_eq]; exact (hCf.2.2.2.2.2 a ha).symm
          · rw [hF'_ne_a hb]
            exact st.hDisjDone a b ha_lt_n hab }, hF'_ne⟩
  · refine ⟨{
      F := st.F
      hUntouched := fun a ha => st.hUntouched a (by omega)
      hFin := st.hFin
      hOpen := st.hOpen
      hForeign := st.hForeign
      hObs := st.hObs
      hHop6 := st.hHop6
      hDisjDone := fun a b ha_lt hab =>
        st.hDisjDone a b (lt_of_le_of_ne (Nat.lt_succ_iff.mp ha_lt) fun h => hex ⟨a, h⟩) hab },
      fun _ _ => rfl⟩

end UnifiedDriverHelpers

section UnifiedDriverExports

/-- **UNCONDITIONAL CLOSURE OF `P1BStep3Unified3PassDriver`** (`m_rad = 6 ≤ 47` hops!):
Constructs globally pairwise core-disjoint balanced Level-7 outlet disks `F7` on `C1.T6`
within `6 ≤ 47` hops from any `P1BStep3ClearCapOffSideCapEngine`. -/
theorem p1bStep3V2_unified3PassDriver_uncond : P1BStep3Unified3PassDriver := by
  intro hEng ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0
  classical
  have hCount : Countable (Σ k, (C1.T6 k).tower.Terminal) :=
    p1bStep3_t6_terminals_countable C1.T6
  obtain ⟨enc, henc⟩ := hCount.exists_injective_nat
  let st0 : P3ADriverState S0 enc 0 := {
    F := S0.cap7_gp
    hUntouched := fun _ _ => rfl
    hFin := fun a => (S0.cap7_fin a a).subset fun p ⟨hne, hEq⟩ =>
      ⟨fun h => hne (Prod.mk.inj h).2, hEq⟩
    hOpen := fun k t u hu =>
      Set.disjoint_left.mp (S0.cap7_open_base k t k)
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr hu, ((S0.cap7_gp k t).disc.disc.extMap_eq _).symm⟩
    hForeign := fun k t m hm =>
      (S0.cap7_foreign_base k t m hm.symm).mono_left (S0.cap7_gp k t).disc.disc.range_core_subset
    hObs := fun k t =>
      (S0.cap7_obs k t).mono_left (S0.cap7_gp k t).disc.disc.range_core_subset
    hHop6 := fun k t _ hx =>
      p1bStep3_symEps1Chain_mono (by omega : 2 ≤ 6) (p3a_cap7_gp_hop2 S0 k t hx)
    hDisjDone := fun _ _ hlt _ => absurd hlt (Nat.not_lt_zero _) }
  let seq : ∀ n : ℕ, P3ADriverState S0 enc n := fun n =>
    Nat.rec st0 (fun k st => (p3a_driverStep hEng hCol S0 henc k st).1) n
  have hSeq_step : ∀ (n : ℕ) (a : Σ k, (C1.T6 k).tower.Terminal), enc a ≠ n →
      (seq (n + 1)).F a.1 a.2 = (seq n).F a.1 a.2 := fun n a ha =>
    (p3a_driverStep hEng hCol S0 henc n (seq n)).2 a ha
  have hSeq_stab : ∀ (a : Σ k, (C1.T6 k).tower.Terminal) (m : ℕ), enc a + 1 ≤ m →
      (seq m).F a.1 a.2 = (seq (enc a + 1)).F a.1 a.2 := by
    intro a m hm
    induction m with
    | zero => omega
    | succ j ih =>
      by_cases hEq : j = enc a
      · subst hEq; rfl
      · exact (hSeq_step j a (fun h => hEq h.symm)).trans (ih (by omega))
  let F7 : ∀ k (t : (C1.T6 k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((C1.T6 k).tower.terminalBoundary t) (C1.T6 k).Φ ((C1.T6 k).D_o t) ((C1.T6 k).U_mod t) :=
    fun k t => (seq (enc ⟨k, t⟩ + 1)).F k t
  have hPair_all : ∀ a b : Σ k, (C1.T6 k).tower.Terminal, a ≠ b →
      Disjoint (range (F7 a.1 a.2).disc.disc.core) (range (F7 b.1 b.2).disc.disc.core) := by
    intro a b hab
    let N := max (enc a) (enc b) + 1
    have haN : enc a + 1 ≤ N := by dsimp [N]; omega
    have hbN : enc b + 1 ≤ N := by dsimp [N]; omega
    have hFa : F7 a.1 a.2 = (seq N).F a.1 a.2 := (hSeq_stab a N haN).symm
    have hFb : F7 b.1 b.2 = (seq N).F b.1 b.2 := (hSeq_stab b N hbN).symm
    rw [hFa, hFb]
    exact (seq N).hDisjDone a b (by dsimp [N]; omega) hab
  exact ⟨F7, 6, by omega,
    fun k t u hu => (seq (enc ⟨k, t⟩ + 1)).hOpen k t u hu,
    fun k t l hkl => (seq (enc ⟨k, t⟩ + 1)).hForeign k t l hkl.symm,
    fun k t => (seq (enc ⟨k, t⟩ + 1)).hObs k t,
    fun k t s hne => hPair_all ⟨k, t⟩ ⟨k, s⟩ (fun h => hne (eq_of_heq (Sigma.mk.inj h).2)),
    fun k l hkl t s => hPair_all ⟨k, t⟩ ⟨l, s⟩ (fun h => hkl (congrArg Sigma.fst h)),
    fun k t x hx => (seq (enc ⟨k, t⟩ + 1)).hHop6 k t x hx⟩

/-- **Single-Hypothesis Reduction of `P1B-3A`** (`P1BDirectV2Step3Sub1_PrecontractAndSeparate`)
to `P1BStep3ClearCapOffSideCapEngine` alone! -/
theorem p1bStep3V2_step3Sub1_of_engine
    (hEng : P1BStep3ClearCapOffSideCapEngine) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_unified_step3Sub1_of_engine_and_driver hEng p1bStep3V2_unified3PassDriver_uncond

/-- **Single-Hypothesis Reduction of `P1BDirectV2Step3`** to `P1BStep3ClearCapOffSideCapEngine` alone! -/
theorem p1bStep3V2_step3_of_engine
    (hEng : P1BStep3ClearCapOffSideCapEngine) :
    P1BDirectV2Step3 :=
  p1bStep3_unified_step3_of_engine_and_driver hEng p1bStep3V2_unified3PassDriver_uncond

/-- **Single-Hypothesis Reduction of Frozen `Poincare4DModern.Core.hP1B_v3`**
(actively wiring unconditionally closed `swarm_p1b_step1_uncond`, `p1bStep2V2_step2_uncond`,
and `p1bStep3V2_unified3PassDriver_uncond`) to `P1BStep3ClearCapOffSideCapEngine` alone! -/
theorem p1bStep3V2_hP1B_v3_of_engine
    (hEng : P1BStep3ClearCapOffSideCapEngine) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_unified_hP1B_v3_of_engine_and_driver hEng p1bStep3V2_unified3PassDriver_uncond

end UnifiedDriverExports

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3V2_unified3PassDriver_uncond
#print axioms Poincare4DModern.Core.p1bStep3V2_step3Sub1_of_engine
#print axioms Poincare4DModern.Core.p1bStep3V2_step3_of_engine
#print axioms Poincare4DModern.Core.p1bStep3V2_hP1B_v3_of_engine
