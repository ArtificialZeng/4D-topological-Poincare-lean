import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D
import Poincare4DModern.Core.OAI_SwarmSep_PartitionThin4D
import Poincare4DModern.Core.OAI_SwarmSep_Round04D
import Poincare4DModern.Core.OAI_SwarmSep_ProperAssembly4D

/-!
# V2 Assembly — Unconditional Global Two-Round Shell Scheduler (`OAI_SwarmSep_V2Assembly_GlobalSep4D`)

Proves the complete global reduction
```lean
theorem swarm_v2Assembly_p1b_sep_of_localBatch :
    V2AssemblyLocalBatchSepHyp → P1BHeight2CoreCapSeparationV3_v2
```
with **0 `sorry`**, **0 warnings**, and standard axioms `[propext, Classical.choice, Quot.sound]`,
using ONLY the hot compiled `.olean`s (`OAI_SwarmSep_V2Assembly_ExteriorCaps4D`,
`OAI_SwarmSep_PartitionThin4D`, `OAI_SwarmSep_Round04D`, `OAI_SwarmSep_OddBatch4D`,
`OAI_SwarmSep_Assemble4D`, `OAI_SwarmSep_ProperAssembly4D`).

## Three-Pass Parallel Scheduling Architecture
1. **Pass 1 (Round 0A — Shells `4p` in parallel)**:
   Runs `V2AssemblyLocalBatchSepHyp` simultaneously on every `q = 2p` inside the pairwise-disjoint
   open even bands `U_even (2p) ⊆ r ⁻¹' sepEvenBand δ_out (2p)`, with active set `shell = 4p`
   and neighbor sets `shell = 4p - 1` (if `p > 0`) and `shell = 4p + 1`.
   Every odd shell participates in at most one Pass-1 batch (`4p - 1 ≢ 4p' + 1 (mod 4)`), and
   distinct original odd neighborhoods are already disjoint (`sepV3_originalOddNhd_disjoint`).
2. **Pass 2 (Round 0B — Shells `4p + 2` in parallel)**:
   Runs `V2AssemblyLocalBatchSepHyp` simultaneously on every `q = 2p + 1` inside `U_even (2p + 1)`,
   with active set `shell = 4p + 2` and neighbor sets `shell = 4p + 1` and `shell = 4p + 3`.
   Since Pass-1 modifications of `4p + 1` live in `U_even (2p)` and those of `4p + 3` live in
   `U_even (2p + 2)`, both are completely disjoint from each other and from `U_even (2p + 1)`.
   After Pass 2, EVERY even cap is balanced, finite, triple-free, pairwise core-disjoint from all
   other even caps and all odd caps, AND all distinct odd shells are pairwise core-disjoint.
3. **Cross-Parity & Mod-4 Odd Frame Thinning + Pass 3 (Round 1 — All Odd Shells `2q + 1` in parallel)**:
   - Applies `sepV3_thinEvenOdd_of_coreClear` to separate all even full frames (`Z₀`, closed by
     `sepEvenOutput_isClosed`) from all odd full frames.
   - Applies `sepFamily_thinAcrossPartition` on odd shells partitioned by `(shell / 2) % 2 = 0` vs `1`,
     combined with radial band disjointness for `|q - q'| ≥ 2`, making ALL distinct odd shells
     full-frame disjoint.
   - Applies `sepLocallyFinite_disjointOpen` to the locally finite, pairwise disjoint compact
     odd-shell packets `A_odd q := ⋃_{shell = 2q+1} (extCoreBody (G_W k) ∪ ⋃ i, range (C_odd k i))`
     inside `U_odd q := (r ⁻¹' sepOddBand δ_out q ∩ OG.obstacleWExtᶜ) \ (ForeignBodies ∪ AllDuals ∪ Z₀)`,
     yielding pairwise disjoint open rooms `V_odd q`.
   - Runs `V2AssemblyLocalBatchSepHyp` in parallel on `E = shell (2q + 1)`, `L_minus = L_plus = ∅`
     inside `V_odd q`, and packages the combined even + odd balanced family via
     `sepBalancedCaps_of_local_surgery` into `Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

section GlobalTwoRoundScheduler

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

private lemma sepEvenBand_disjoint (δ : ControlRadius) {q q' : ℕ} (hqq' : q ≠ q') :
    Disjoint (sepEvenBand δ q) (sepEvenBand δ q') :=
  (sepEvenBand_pairwise_disjoint_closure δ hqq').mono subset_closure subset_closure

private lemma sepShellBand_even_eq (δ : ControlRadius) (q : ℕ) :
    sepShellBand δ (2 * q) = sepEvenBand δ q := by
  have h0 : (2 * q) % 2 = 0 := by omega
  have h1 : (2 * q) / 2 = q := by omega
  simp only [sepShellBand, h0, ↓reduceIte, h1]

private lemma sepShellBand_odd_eq (δ : ControlRadius) (q : ℕ) :
    sepShellBand δ (2 * q + 1) = sepOddBand δ q := by
  have h0 : (2 * q + 1) % 2 ≠ 0 := by omega
  have h1 : (2 * q + 1) / 2 = q := by omega
  simp only [sepShellBand, ite_eq_right h0, h1]

private lemma sepOddBand_disjoint_even_right (δ : ControlRadius) (q : ℕ) :
    Disjoint (sepOddBand δ q) (sepEvenBand δ (q + 2)) := by
  rw [← sepShellBand_odd_eq δ q, ← sepShellBand_even_eq δ (q + 2)]
  apply sepShellBand_disjoint_of_last_lt_first δ
  unfold sepShellLast sepShellFirst
  omega

private lemma sepEvenBand_disjoint_odd_right (δ : ControlRadius) (q : ℕ) :
    Disjoint (sepEvenBand δ q) (sepOddBand δ (q + 1)) := by
  rw [← sepShellBand_even_eq δ q, ← sepShellBand_odd_eq δ (q + 1)]
  apply sepShellBand_disjoint_of_last_lt_first δ
  unfold sepShellLast sepShellFirst
  omega

private lemma cap_range_disjoint_foreign_body
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    {k : OG.κ} {i : Height2CapIndex (G_W k)}
    (C : SmoothCap4D (height2CapBoundary (G_W k) i))
    (hOpen : ∀ l, Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    {l : OG.κ} (hkl : k ≠ l) :
    Disjoint (range C.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
  ((hOpen l).union_left
    ((hBody hkl).mono_left (height2CapBoundary_subset_body (G_W k) i))).mono_left
    (sepCap_range_subset_open_union_boundary C)

private lemma cap_range_subset_obstacleWExt_compl
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    {k : OG.κ} {i : Height2CapIndex (G_W k)}
    (C : SmoothCap4D (height2CapBoundary (G_W k) i))
    (hOpenExt : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) :
    range C.disc.framing ⊆ OG.obstacleWExtᶜ := by
  refine (sepCap_range_subset_open_union_boundary C).trans (union_subset hOpenExt ?_)
  have hBdySub : range (height2CapBoundary (G_W k) i).map ⊆ extCoreBody (G_W k) :=
    height2CapBoundary_subset_extCoreBody (G_W k) i
  have hDisj : Disjoint (extCoreBody (G_W k)) OG.obstacleWExt :=
    extCoreBody_disjoint_obstacleWExt hN₀_disj hN₀_outer hN₀_other hGW_sub k
  exact hBdySub.trans (disjoint_left.mp hDisj)

private lemma cap_range_subset_enlargedNhd
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    {k : OG.κ} {i : Height2CapIndex (G_W k)}
    (C : SmoothCap4D (height2CapBoundary (G_W k) i))
    (hBand : range C.disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k))
    (hExt : range C.disc.framing ⊆ OG.obstacleWExtᶜ)
    (hOpen : ∀ l, Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) :
    range C.disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k := by
  intro x hx
  right
  refine ⟨⟨hExt hx, ?_⟩, hBand hx⟩
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨⟨l, hlk⟩, hxl⟩
  exact Set.disjoint_left.mp (cap_range_disjoint_foreign_body hBody C hOpen hlk.symm) hx hxl

private lemma locallyFinite_capFamily_of_subset_enlargedNhd
    (hNlf_sep : LocallyFinite (sepEnlargedNhd OG N₀ G_W))
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hSub : ∀ k i, range (C k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k) :
    LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (C j.1 j.2).disc.framing) := by
  intro x
  obtain ⟨V, hV, hF⟩ := hNlf_sep x
  refine ⟨V, hV, ?_⟩
  have hP : (Sigma.fst : (Σ k, Height2CapIndex (G_W k)) → OG.κ) ⁻¹'
      {k | (sepEnlargedNhd OG N₀ G_W k ∩ V).Nonempty} |>.Finite := by
    apply hF.preimage'
    intro k _
    apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image
      (Sigma.mk k)).subset
    rintro ⟨l, i⟩ hl
    change l = k at hl
    subst l
    exact ⟨i, trivial, rfl⟩
  exact hP.subset fun ⟨k, i⟩ ⟨y, hy, hyV⟩ => ⟨y, hSub k i hy, hyV⟩

/-- **Unconditional Global Two-Round Shell Assembly (`swarm_v2Assembly_p1b_sep_of_localBatch`)**:
Reduces Frontier #4 (`P1BHeight2CoreCapSeparationV3_v2`) completely and unconditionally to the
finite-batch local exterior surgery interface `V2AssemblyLocalBatchSepHyp` (with 0 `sorry`,
0 warnings, and standard axioms `[propext, Classical.choice, Quot.sound]`). -/
theorem swarm_v2Assembly_p1b_sep_of_localBatch
    (hBatch : V2AssemblyLocalBatchSepHyp) :
    P1BHeight2CoreCapSeparationV3_v2 := by
  classical
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀
    hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
    hBody_pw _hCapBody_cross hInner_GW Q hNlf Cgen _Ctf _Ncopy _hNcopy_sub _hNcopy_foreign _hFactory
  -- Basic closed ambient obstacle sets and `sepEnlargedNhd` axioms
  have hN₀_band : ∀ k, N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := fun k =>
    small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
  obtain ⟨_hNsup, _hNdisj, _hNouter, _hNother, _hNsmall, hNsep_lf, _hNint⟩ :=
    sepEnlargedNhd_axioms hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other hInner_GW hNlf
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let AllDuals : Set M := ⋃ l : OG.κ, range (Q.dual l).framing
  have hAllDuals_closed : IsClosed AllDuals :=
    (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let ForeignBodies (S : Set OG.κ) : Set M :=
    ⋃ l : {l : OG.κ // l ∉ S}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier
  have hForeign_closed : ∀ S : Set OG.κ, IsClosed (ForeignBodies S) := fun S =>
    ((hNlf.subset fun l =>
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  -- Initial caps `C₀`
  let C₀ : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i => (Cgen k).cap i
  have hC₀_ext : ∀ k i, range (C₀ k i).disc.framing ⊆ OG.obstacleWExtᶜ := fun k i =>
    cap_range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub
      (C₀ k i) ((Cgen k).cap_open_ext i)
  have hC₀_self : ∀ k i (x y : ClosedD2), x ≠ y →
      (C₀ k i).disc.core x = (C₀ k i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (C₀ k i).disc)
        (discCoreMap4D (C₀ k i).disc) x.1 y.1 ≠ 0 := by
    intro k i x y hxy hEq
    have hEq' : discCoreMap4D (C₀ k i).disc x.1 = discCoreMap4D (C₀ k i).disc y.1 := by
      change (C₀ k i).disc.extMap (euc2ProdToEuc4 (x.1, 0)) =
        (C₀ k i).disc.extMap (euc2ProdToEuc4 (y.1, 0))
      have hx0 := (C₀ k i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hy0 := (C₀ k i).disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact hx0.trans (hEq.trans hy0.symm)
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
      ((Cgen k).cap_self_transverse i x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)))
  -- Even-band working rooms `U_even q` and shell sets `E_even q`, `L_minus q`, `L_plus q`
  let E_even (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q}
  let L_minus (q : ℕ) : Set OG.κ := if q = 0 then ∅ else {k | sepGropeShell OG k = 2 * q - 1}
  let L_plus (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q + 1}
  have hE_even_fin (q : ℕ) : (E_even q).Finite := sepGropeShell_fiber_finite hGW_sub hNlf (2 * q)
  have hLm_fin (q : ℕ) : (L_minus q).Finite := by
    dsimp only [L_minus]; split_ifs
    · exact finite_empty
    · exact sepGropeShell_fiber_finite hGW_sub hNlf (2 * q - 1)
  have hLp_fin (q : ℕ) : (L_plus q).Finite := sepGropeShell_fiber_finite hGW_sub hNlf (2 * q + 1)
  have hE_Lm (q : ℕ) : Disjoint (E_even q) (L_minus q) := by
    rw [Set.disjoint_left]; intro k hk hm
    dsimp only [L_minus] at hm; split_ifs at hm with hq
    · exact hm
    · change sepGropeShell OG k = 2 * q at hk
      change sepGropeShell OG k = 2 * q - 1 at hm
      omega
  have hE_Lp (q : ℕ) : Disjoint (E_even q) (L_plus q) := by
    rw [Set.disjoint_left]; intro k hk hp
    change sepGropeShell OG k = 2 * q at hk
    change sepGropeShell OG k = 2 * q + 1 at hp
    omega
  have hLm_Lp (q : ℕ) : Disjoint (L_minus q) (L_plus q) := by
    rw [Set.disjoint_left]; intro k hm hp
    dsimp only [L_minus] at hm; split_ifs at hm with hq
    · exact hm
    · change sepGropeShell OG k = 2 * q - 1 at hm
      change sepGropeShell OG k = 2 * q + 1 at hp
      omega
  let U_even (q : ℕ) : Set M :=
    (r ⁻¹' sepEvenBand δ_out q ∩ OG.obstacleWExtᶜ) \ (ForeignBodies (E_even q) ∪ AllDuals)
  have hU_even_open (q : ℕ) : IsOpen (U_even q) :=
    (((isOpen_sepEvenBand δ_out q).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff ((hForeign_closed (E_even q)).union hAllDuals_closed)
  have hU_even_ext (q : ℕ) : Disjoint (U_even q) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hobs => hx.1.2 hobs
  have hU_even_dual (q : ℕ) (l : OG.κ) : Disjoint (U_even q) (range (Q.dual l).framing) :=
    Set.disjoint_left.mpr fun _ hx hd => hx.2 (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))
  have hU_even_foreign (q : ℕ) (l : OG.κ) (hl : l ∉ E_even q) :
      Disjoint (U_even q) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
    Set.disjoint_left.mpr fun _ hx hb => hx.2 (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩))
  have hU_even_coreBody (q : ℕ) (k : OG.κ) (hk : k ∈ E_even q) : extCoreBody (G_W k) ⊆ U_even q := by
    intro x hx
    have hBand : r x ∈ sepEvenBand δ_out q := by
      have h1 := hN₀_band k (interior_subset (extCoreBody_subset_interior_N0 hGW_int k hx))
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at h1
      have hk' : sepGropeShell OG k = 2 * q := hk
      rwa [hk', sepShellBand_even_eq] at h1
    refine ⟨⟨hBand, Set.disjoint_left.mp
      (extCoreBody_disjoint_obstacleWExt hN₀_disj hN₀_outer hN₀_other hGW_sub k) hx⟩, ?_⟩
    rintro (hF | hD)
    · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
      have hkl : k ≠ l := fun h => hl (h ▸ hk)
      exact Set.disjoint_left.mp (extCoreBody_disjoint_foreign_body hBody_pw hkl) hx hxl
    · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
      exact Set.disjoint_left.mp (extCoreBody_disjoint_dual Q k l) hx hxl
  have hC₀_in_U_even (q : ℕ) (k : OG.κ) (hk : k ∈ E_even q) (i : Height2CapIndex (G_W k)) :
      range (C₀ k i).disc.framing ⊆ U_even q := by
    intro x hx
    have hBand : r x ∈ sepEvenBand δ_out q := by
      have h1 := hN₀_band k ((Cgen k).cap_sub i hx)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at h1
      have hk' : sepGropeShell OG k = 2 * q := hk
      rwa [hk', sepShellBand_even_eq] at h1
    refine ⟨⟨hBand, hC₀_ext k i hx⟩, ?_⟩
    rintro (hF | hD)
    · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
      have hkl : k ≠ l := fun h => hl (h ▸ hk)
      exact Set.disjoint_left.mp ((Cgen k).cap_foreign_body i l hkl) hx hxl
    · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
      exact Set.disjoint_left.mp ((Cgen k).cap_dual i l) hx hxl
  have hU_even_disj : ∀ {q q' : ℕ}, q ≠ q' → Disjoint (U_even q) (U_even q') := by
    intro q q' hqq'
    rw [Set.disjoint_left]
    intro x hx hx'
    exact Set.disjoint_left.mp (sepEvenBand_disjoint δ_out hqq') hx.1.1 hx'.1.1

  -- ### Pass 1 (Round 0A): Shells `4p` in parallel inside `U_even (2p)`
  have hPass1_ex : ∀ p : ℕ,
      ∃ C_A : ∀ k : OG.κ, k ∈ E_even (2 * p) ∪ L_minus (2 * p) ∪ L_plus (2 * p) →
          ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k (hk : k ∈ E_even (2 * p)) i,
          range (C_A k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_even (2 * p)) ∧
        (∀ k hk i (pt : StandardHandle),
          k ∉ E_even (2 * p) → (C₀ k i).disc.framing pt ∉ U_even (2 * p) →
            (C_A k hk i).disc.framing pt = (C₀ k i).disc.framing pt) ∧
        (∀ k hk i (pt : StandardHandle),
          k ∉ E_even (2 * p) → (C_A k hk i).disc.framing pt ≠ (C₀ k i).disc.framing pt →
            (C_A k hk i).disc.framing pt ∈ U_even (2 * p)) ∧
        (∀ k hk i l,
          Disjoint ((C_A k hk i).disc.framing '' {pt : StandardHandle | (pt.1 : Euc2) ∈ OpenD2})
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k hk i l,
          Disjoint (range (C_A k hk i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ E_even (2 * p)) i₁ k₂ (hk₂ : k₂ ∈ E_even (2 * p)) i₂,
          (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C_A k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C_A k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ E_even (2 * p)) i₁ k₂ hk₂ i₂, k₂ ∉ E_even (2 * p) →
          Disjoint (range (C_A k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C_A k₂ hk₂ i₂).disc.core)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ L_minus (2 * p)) k₂ (hk₂ : k₂ ∈ L_plus (2 * p)) i₁ i₂,
          Disjoint (range (C_A k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
            (range (C_A k₂ (Or.inr hk₂) i₂).disc.core)) ∧
        (∀ k hk i (x y : ClosedD2), x ≠ y →
          (C_A k hk i).disc.core x = (C_A k hk i).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_A k hk i).disc)
            (discCoreMap4D (C_A k hk i).disc) x.1 y.1 ≠ 0) ∧
        (∀ k (hk : k ∈ E_even (2 * p)) i,
          {pt : ClosedD2 × ClosedD2 | pt.1 ≠ pt.2 ∧
            (C_A k (Or.inl (Or.inl hk)) i).disc.core pt.1 =
            (C_A k (Or.inl (Or.inl hk)) i).disc.core pt.2}.Finite) ∧
        (∀ k (hk : k ∈ E_even (2 * p)) i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (C_A k (Or.inl (Or.inl hk)) i).disc.core x =
            (C_A k (Or.inl (Or.inl hk)) i).disc.core y →
          (C_A k (Or.inl (Or.inl hk)) i).disc.core x ≠
            (C_A k (Or.inl (Or.inl hk)) i).disc.core z) ∧
        (∀ k (hk : k ∈ E_even (2 * p)) i,
          discSelfInterSignSum P.orient (C_A k (Or.inl (Or.inl hk)) i).disc = 0) := by
    intro p
    refine hBatch OG N₀ G_W Q hBody_pw (E_even (2 * p)) (L_minus (2 * p)) (L_plus (2 * p))
      (hE_even_fin (2 * p)) (hLm_fin (2 * p)) (hLp_fin (2 * p))
      (hE_Lm (2 * p)) (hE_Lp (2 * p)) (hLm_Lp (2 * p))
      (U_even (2 * p)) (hU_even_open (2 * p)) (hU_even_ext (2 * p)) (hU_even_dual (2 * p))
      (hU_even_foreign (2 * p)) (hU_even_coreBody (2 * p))
      (fun k _ i => C₀ k i)
      (fun k hk i => hC₀_in_U_even (2 * p) k hk i)
      (fun k _ i l => (Cgen k).cap_open_body i l)
      (fun k _ i l => (Cgen k).cap_dual i l)
      (fun k _ i x y hxy hEq => hC₀_self k i x y hxy hEq)
      ?_
    intro k₁ hk₁ k₂ hk₂ i₁ i₂
    dsimp only [L_minus] at hk₁
    split_ifs at hk₁ with hp0
    · exact hk₁.elim
    · have hs₁ : sepGropeShell OG k₁ = 2 * (2 * p) - 1 := hk₁
      have hs₂ : sepGropeShell OG k₂ = 2 * (2 * p) + 1 := hk₂
      exact (sepV3_originalOddNhd_disjoint hN₀_small hGW_sub (by omega) (by omega) (by omega)).mono
        ((C₀ k₁ i₁).disc.range_core_subset.trans ((Cgen k₁).cap_sub i₁))
        ((C₀ k₂ i₂).disc.range_core_subset.trans ((Cgen k₂).cap_sub i₂))
  choose C_A hA_sub hA_unch hA_mod hA_openBody hA_dual hA_EE hA_EL hA_LL hA_self
    hA_fin hA_nt hA_bal using hPass1_ex
  -- Assemble global family `C₁` after Pass 1
  have hCA_eq : ∀ {p₁ p₂ : ℕ} {k : OG.κ} {h₁ h₂} {i : Height2CapIndex (G_W k)},
      p₁ = p₂ → C_A p₁ k h₁ i = C_A p₂ k h₂ i := by
    rintro p₁ p₂ k h₁ h₂ i rfl; rfl
  let C₁ : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 4 = 0 then
        C_A (sepGropeShell OG k / 4) k (Or.inl (Or.inl (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) by omega))) i
      else if h1 : sepGropeShell OG k % 4 = 1 then
        C_A (sepGropeShell OG k / 4) k (Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) + 1 by omega)) i
      else if h3 : sepGropeShell OG k % 4 = 3 then
        C_A (sepGropeShell OG k / 4 + 1) k
          (Or.inl (Or.inr (by
            dsimp only [L_minus]
            rw [ite_eq_right (by omega)]
            show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4 + 1)) - 1
            omega))) i
      else
        C₀ k i
  -- Clean characterization lemmas for `C₁` on each residue mod 4
  have hC₁_mod0 : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ E_even (2 * p)) (i : Height2CapIndex (G_W k)),
      C₁ k i = C_A p k (Or.inl (Or.inl hk)) i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p := by change sepGropeShell OG k = 2 * (2 * p) at hk; omega
    dsimp only [C₁]; rw [dite_eq_left (by omega)]
    exact hCA_eq (by omega)
  have hC₁_mod1 : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ L_plus (2 * p)) (i : Height2CapIndex (G_W k)),
      C₁ k i = C_A p k (Or.inr hk) i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p + 1 := by change sepGropeShell OG k = 2 * (2 * p) + 1 at hk; omega
    dsimp only [C₁]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact hCA_eq (by omega)
  have hC₁_mod2 : ∀ (p : ℕ) (k : OG.κ) (_hk : k ∈ E_even (2 * p + 1)) (i : Height2CapIndex (G_W k)),
      C₁ k i = C₀ k i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p + 2 := by change sepGropeShell OG k = 2 * (2 * p + 1) at hk; omega
    dsimp only [C₁]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have hC₁_mod3 : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ L_minus (2 * p)) (i : Height2CapIndex (G_W k)),
      C₁ k i = C_A p k (Or.inl (Or.inr hk)) i := by
    intro p k hk i
    dsimp only [L_minus] at hk
    split_ifs at hk with hp0
    · exact hk.elim
    · have hm : sepGropeShell OG k = 4 * p - 1 := by change sepGropeShell OG k = 2 * (2 * p) - 1 at hk; omega
      dsimp only [C₁]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      exact hCA_eq (by omega)
  -- Global invariants of `C₁`
  have hC₁_openBody : ∀ k i l,
      Disjoint ((C₁ k i).disc.framing '' {pt : StandardHandle | (pt.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    intro k i l; dsimp only [C₁]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hA_openBody _ _ _ _ _
    · rw [dite_eq_right h0]
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hA_openBody _ _ _ _ _
      · rw [dite_eq_right h1]
        by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hA_openBody _ _ _ _ _
        · rw [dite_eq_right h3]; exact (Cgen k).cap_open_body i l
  have hC₁_dual : ∀ k i l,
      Disjoint (range (C₁ k i).disc.framing) (range (Q.dual l).framing) := by
    intro k i l; dsimp only [C₁]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hA_dual _ _ _ _ _
    · rw [dite_eq_right h0]
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hA_dual _ _ _ _ _
      · rw [dite_eq_right h1]
        by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hA_dual _ _ _ _ _
        · rw [dite_eq_right h3]; exact (Cgen k).cap_dual i l
  have hC₁_self : ∀ k i (x y : ClosedD2), x ≠ y →
      (C₁ k i).disc.core x = (C₁ k i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (C₁ k i).disc)
        (discCoreMap4D (C₁ k i).disc) x.1 y.1 ≠ 0 := by
    intro k i x y hxy hEq; dsimp only [C₁] at hEq ⊢
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0] at hEq ⊢; exact hA_self _ _ _ _ _ _ hxy hEq
    · rw [dite_eq_right h0] at hEq ⊢
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1] at hEq ⊢; exact hA_self _ _ _ _ _ _ hxy hEq
      · rw [dite_eq_right h1] at hEq ⊢
        by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3] at hEq ⊢; exact hA_self _ _ _ _ _ _ hxy hEq
        · rw [dite_eq_right h3] at hEq ⊢; exact hC₀_self k i x y hxy hEq
  have hC₁_mod1_sub : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ L_plus (2 * p)) (i : Height2CapIndex (G_W k)),
      range (C₁ k i).disc.framing ⊆ N₀ k ∪ U_even (2 * p) := by
    intro p k hk i
    rw [hC₁_mod1 p k hk i]
    rintro _ ⟨pt, rfl⟩
    by_cases heq : (C_A p k (Or.inr hk) i).disc.framing pt = (C₀ k i).disc.framing pt
    · left; rw [heq]; exact (Cgen k).cap_sub i ⟨pt, rfl⟩
    · right
      have hne : k ∉ E_even (2 * p) := Set.disjoint_right.mp (hE_Lp (2 * p)) hk
      exact hA_mod p k (Or.inr hk) i pt hne heq
  have hC₁_mod3_sub : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ L_minus (2 * p)) (i : Height2CapIndex (G_W k)),
      range (C₁ k i).disc.framing ⊆ N₀ k ∪ U_even (2 * p) := by
    intro p k hk i
    rw [hC₁_mod3 p k hk i]
    rintro _ ⟨pt, rfl⟩
    by_cases heq : (C_A p k (Or.inl (Or.inr hk)) i).disc.framing pt = (C₀ k i).disc.framing pt
    · left; rw [heq]; exact (Cgen k).cap_sub i ⟨pt, rfl⟩
    · right
      have hne : k ∉ E_even (2 * p) := Set.disjoint_right.mp (hE_Lm (2 * p)) hk
      exact hA_mod p k (Or.inl (Or.inr hk)) i pt hne heq

  -- ### Pass 2 (Round 0B): Shells `4p + 2` in parallel inside `U_even (2p + 1)`
  have hPass2_ex : ∀ p : ℕ,
      ∃ C_B : ∀ k : OG.κ, k ∈ E_even (2 * p + 1) ∪ L_minus (2 * p + 1) ∪ L_plus (2 * p + 1) →
          ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k (hk : k ∈ E_even (2 * p + 1)) i,
          range (C_B k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_even (2 * p + 1)) ∧
        (∀ k hk i (pt : StandardHandle),
          k ∉ E_even (2 * p + 1) → (C₁ k i).disc.framing pt ∉ U_even (2 * p + 1) →
            (C_B k hk i).disc.framing pt = (C₁ k i).disc.framing pt) ∧
        (∀ k hk i (pt : StandardHandle),
          k ∉ E_even (2 * p + 1) → (C_B k hk i).disc.framing pt ≠ (C₁ k i).disc.framing pt →
            (C_B k hk i).disc.framing pt ∈ U_even (2 * p + 1)) ∧
        (∀ k hk i l,
          Disjoint ((C_B k hk i).disc.framing '' {pt : StandardHandle | (pt.1 : Euc2) ∈ OpenD2})
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k hk i l,
          Disjoint (range (C_B k hk i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ E_even (2 * p + 1)) i₁ k₂ (hk₂ : k₂ ∈ E_even (2 * p + 1)) i₂,
          (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C_B k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C_B k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ E_even (2 * p + 1)) i₁ k₂ hk₂ i₂, k₂ ∉ E_even (2 * p + 1) →
          Disjoint (range (C_B k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C_B k₂ hk₂ i₂).disc.core)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ L_minus (2 * p + 1)) k₂ (hk₂ : k₂ ∈ L_plus (2 * p + 1)) i₁ i₂,
          Disjoint (range (C_B k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
            (range (C_B k₂ (Or.inr hk₂) i₂).disc.core)) ∧
        (∀ k hk i (x y : ClosedD2), x ≠ y →
          (C_B k hk i).disc.core x = (C_B k hk i).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_B k hk i).disc)
            (discCoreMap4D (C_B k hk i).disc) x.1 y.1 ≠ 0) ∧
        (∀ k (hk : k ∈ E_even (2 * p + 1)) i,
          {pt : ClosedD2 × ClosedD2 | pt.1 ≠ pt.2 ∧
            (C_B k (Or.inl (Or.inl hk)) i).disc.core pt.1 =
            (C_B k (Or.inl (Or.inl hk)) i).disc.core pt.2}.Finite) ∧
        (∀ k (hk : k ∈ E_even (2 * p + 1)) i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (C_B k (Or.inl (Or.inl hk)) i).disc.core x =
            (C_B k (Or.inl (Or.inl hk)) i).disc.core y →
          (C_B k (Or.inl (Or.inl hk)) i).disc.core x ≠
            (C_B k (Or.inl (Or.inl hk)) i).disc.core z) ∧
        (∀ k (hk : k ∈ E_even (2 * p + 1)) i,
          discSelfInterSignSum P.orient (C_B k (Or.inl (Or.inl hk)) i).disc = 0) := by
    intro p
    refine hBatch OG N₀ G_W Q hBody_pw (E_even (2 * p + 1)) (L_minus (2 * p + 1)) (L_plus (2 * p + 1))
      (hE_even_fin (2 * p + 1)) (hLm_fin (2 * p + 1)) (hLp_fin (2 * p + 1))
      (hE_Lm (2 * p + 1)) (hE_Lp (2 * p + 1)) (hLm_Lp (2 * p + 1))
      (U_even (2 * p + 1)) (hU_even_open (2 * p + 1)) (hU_even_ext (2 * p + 1)) (hU_even_dual (2 * p + 1))
      (hU_even_foreign (2 * p + 1)) (hU_even_coreBody (2 * p + 1))
      (fun k _ i => C₁ k i)
      (fun k hk i => by rw [hC₁_mod2 p k hk i]; exact hC₀_in_U_even (2 * p + 1) k hk i)
      (fun k _ i l => hC₁_openBody k i l)
      (fun k _ i l => hC₁_dual k i l)
      (fun k _ i x y hxy hEq => hC₁_self k i x y hxy hEq)
      ?_
    intro k₁ hk₁ k₂ hk₂ i₁ i₂
    have hs₁ : sepGropeShell OG k₁ = 4 * p + 1 := by
      dsimp only [L_minus] at hk₁; rw [ite_eq_right (by omega)] at hk₁
      change sepGropeShell OG k₁ = 2 * (2 * p + 1) - 1 at hk₁; omega
    have hs₂ : sepGropeShell OG k₂ = 4 * p + 3 := by
      change sepGropeShell OG k₂ = 2 * (2 * p + 1) + 1 at hk₂; omega
    have hk₁_lp : k₁ ∈ L_plus (2 * p) := by show sepGropeShell OG k₁ = 2 * (2 * p) + 1; omega
    have hk₂_lm : k₂ ∈ L_minus (2 * (p + 1)) := by
      dsimp only [L_minus]; rw [ite_eq_right (by omega)]
      show sepGropeShell OG k₂ = 2 * (2 * (p + 1)) - 1; omega
    refine Disjoint.mono
      ((C₁ k₁ i₁).disc.range_core_subset.trans (hC₁_mod1_sub p k₁ hk₁_lp i₁))
      ((C₁ k₂ i₂).disc.range_core_subset.trans (hC₁_mod3_sub (p + 1) k₂ hk₂_lm i₂)) ?_
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · exact sepV3_originalOddNhd_disjoint hN₀_small hGW_sub (by omega) (by omega) (by omega)
    · rw [Set.disjoint_left]; intro x hx1 hx2
      have h1 := hN₀_band k₁ hx1
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k₁) at h1
      rw [show sepGropeShell OG k₁ = 2 * (2 * p) + 1 by omega, sepShellBand_odd_eq] at h1
      have h2' : r x ∈ sepEvenBand δ_out (2 * (p + 1)) := hx2.1.1
      have h2 : r x ∈ sepEvenBand δ_out (2 * p + 2) := by
        rwa [show 2 * (p + 1) = 2 * p + 2 by omega] at h2'
      exact Set.disjoint_left.mp (sepOddBand_disjoint_even_right δ_out (2 * p)) h1 h2
    · rw [Set.disjoint_left]; intro x hx1 hx2
      have h2 := hN₀_band k₂ hx2
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k₂) at h2
      rw [show sepGropeShell OG k₂ = 2 * (2 * p + 1) + 1 by omega, sepShellBand_odd_eq] at h2
      exact Set.disjoint_left.mp (sepEvenBand_disjoint_odd_right δ_out (2 * p)) hx1.1.1 h2
    · exact hU_even_disj (by omega)
  choose C_B hB_sub hB_unch hB_mod hB_openBody hB_dual hB_EE hB_EL hB_LL hB_self
    hB_fin hB_nt hB_bal using hPass2_ex
  -- Assemble global family `C₂` after Pass 2
  have hCB_eq : ∀ {p₁ p₂ : ℕ} {k : OG.κ} {h₁ h₂} {i : Height2CapIndex (G_W k)},
      p₁ = p₂ → C_B p₁ k h₁ i = C_B p₂ k h₂ i := by
    rintro p₁ p₂ k h₁ h₂ i rfl; rfl
  let C₂ : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 4 = 0 then
        C₁ k i
      else if h1 : sepGropeShell OG k % 4 = 1 then
        C_B (sepGropeShell OG k / 4) k
          (Or.inl (Or.inr (by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) - 1; omega))) i
      else if h2 : sepGropeShell OG k % 4 = 2 then
        C_B (sepGropeShell OG k / 4) k
          (Or.inl (Or.inl (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) by omega))) i
      else
        C_B (sepGropeShell OG k / 4) k
          (Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) + 1 by omega)) i
  -- Clean characterization lemmas for `C₂` on each residue mod 4
  have hC₂_mod0 : ∀ (p : ℕ) (k : OG.κ) (_hk : k ∈ E_even (2 * p)) (i : Height2CapIndex (G_W k)),
      C₂ k i = C₁ k i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p := by change sepGropeShell OG k = 2 * (2 * p) at hk; omega
    dsimp only [C₂]; rw [dite_eq_left (by omega)]
  have hC₂_mod1 : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ L_minus (2 * p + 1)) (i : Height2CapIndex (G_W k)),
      C₂ k i = C_B p k (Or.inl (Or.inr hk)) i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p + 1 := by
      dsimp only [L_minus] at hk; rw [ite_eq_right (by omega)] at hk
      change sepGropeShell OG k = 2 * (2 * p + 1) - 1 at hk; omega
    dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    exact hCB_eq (by omega)
  have hC₂_mod2 : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ E_even (2 * p + 1)) (i : Height2CapIndex (G_W k)),
      C₂ k i = C_B p k (Or.inl (Or.inl hk)) i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p + 2 := by change sepGropeShell OG k = 2 * (2 * p + 1) at hk; omega
    dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    exact hCB_eq (by omega)
  have hC₂_mod3 : ∀ (p : ℕ) (k : OG.κ) (hk : k ∈ L_plus (2 * p + 1)) (i : Height2CapIndex (G_W k)),
      C₂ k i = C_B p k (Or.inr hk) i := by
    intro p k hk i
    have hm : sepGropeShell OG k = 4 * p + 3 := by change sepGropeShell OG k = 2 * (2 * p + 1) + 1 at hk; omega
    dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    exact hCB_eq (by omega)
  -- Global invariants of `C₂`
  have hC₂_openBody : ∀ k i l,
      Disjoint ((C₂ k i).disc.framing '' {pt : StandardHandle | (pt.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    intro k i l; dsimp only [C₂]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hC₁_openBody k i l
    · rw [dite_eq_right h0]
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hB_openBody _ _ _ _ _
      · rw [dite_eq_right h1]
        by_cases h2 : sepGropeShell OG k % 4 = 2
        · rw [dite_eq_left h2]; exact hB_openBody _ _ _ _ _
        · rw [dite_eq_right h2]; exact hB_openBody _ _ _ _ _
  have hC₂_dual : ∀ k i l,
      Disjoint (range (C₂ k i).disc.framing) (range (Q.dual l).framing) := by
    intro k i l; dsimp only [C₂]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hC₁_dual k i l
    · rw [dite_eq_right h0]
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hB_dual _ _ _ _ _
      · rw [dite_eq_right h1]
        by_cases h2 : sepGropeShell OG k % 4 = 2
        · rw [dite_eq_left h2]; exact hB_dual _ _ _ _ _
        · rw [dite_eq_right h2]; exact hB_dual _ _ _ _ _
  have hC₂_self : ∀ k i (x y : ClosedD2), x ≠ y →
      (C₂ k i).disc.core x = (C₂ k i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (C₂ k i).disc)
        (discCoreMap4D (C₂ k i).disc) x.1 y.1 ≠ 0 := by
    intro k i x y hxy hEq; dsimp only [C₂] at hEq ⊢
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0] at hEq ⊢; exact hC₁_self k i x y hxy hEq
    · rw [dite_eq_right h0] at hEq ⊢
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1] at hEq ⊢; exact hB_self _ _ _ _ _ _ hxy hEq
      · rw [dite_eq_right h1] at hEq ⊢
        by_cases h2 : sepGropeShell OG k % 4 = 2
        · rw [dite_eq_left h2] at hEq ⊢; exact hB_self _ _ _ _ _ _ hxy hEq
        · rw [dite_eq_right h2] at hEq ⊢; exact hB_self _ _ _ _ _ _ hxy hEq
  have hC₂_even_sub : ∀ (q : ℕ) (k : OG.κ) (_hk : sepGropeShell OG k = 2 * q)
      (i : Height2CapIndex (G_W k)), range (C₂ k i).disc.framing ⊆ U_even q := by
    intro q k hk i
    by_cases hq : q % 2 = 0
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
      have hkE : k ∈ E_even (2 * p) := hk
      rw [hC₂_mod0 p k hkE i, hC₁_mod0 p k hkE i]
      exact hA_sub p k hkE i
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
      have hkE : k ∈ E_even (2 * p + 1) := hk
      rw [hC₂_mod2 p k hkE i]
      exact hB_sub p k hkE i
  have hC₂_odd_sub_union : ∀ (q : ℕ) (k : OG.κ) (_hk : sepGropeShell OG k = 2 * q + 1)
      (i : Height2CapIndex (G_W k)),
      range (C₂ k i).disc.framing ⊆ N₀ k ∪ U_even q ∪ U_even (q + 1) := by
    intro q k hk i
    by_cases hq : q % 2 = 0
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
      have hk_lm : k ∈ L_minus (2 * p + 1) := by
        dsimp only [L_minus]; rw [ite_eq_right (by omega)]
        show sepGropeShell OG k = 2 * (2 * p + 1) - 1; omega
      have hk_lp : k ∈ L_plus (2 * p) := by show sepGropeShell OG k = 2 * (2 * p) + 1; omega
      rw [hC₂_mod1 p k hk_lm i]
      rintro _ ⟨pt, rfl⟩
      by_cases heq : (C_B p k (Or.inl (Or.inr hk_lm)) i).disc.framing pt = (C₁ k i).disc.framing pt
      · left; rw [heq]; exact hC₁_mod1_sub p k hk_lp i ⟨pt, rfl⟩
      · right
        have hne : k ∉ E_even (2 * p + 1) := Set.disjoint_right.mp (hE_Lm (2 * p + 1)) hk_lm
        exact hB_mod p k (Or.inl (Or.inr hk_lm)) i pt hne heq
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
      have hk_lp : k ∈ L_plus (2 * p + 1) := by show sepGropeShell OG k = 2 * (2 * p + 1) + 1; omega
      have hk_lm : k ∈ L_minus (2 * (p + 1)) := by
        dsimp only [L_minus]; rw [ite_eq_right (by omega)]
        show sepGropeShell OG k = 2 * (2 * (p + 1)) - 1; omega
      rw [hC₂_mod3 p k hk_lp i]
      rintro _ ⟨pt, rfl⟩
      by_cases heq : (C_B p k (Or.inr hk_lp) i).disc.framing pt = (C₁ k i).disc.framing pt
      · rw [heq]
        rcases hC₁_mod3_sub (p + 1) k hk_lm i ⟨pt, rfl⟩ with hN | hU
        · exact Or.inl (Or.inl hN)
        · exact Or.inr (by simpa only [show 2 * p + 1 + 1 = 2 * (p + 1) by omega] using hU)
      · left; right
        have hne : k ∉ E_even (2 * p + 1) := Set.disjoint_right.mp (hE_Lp (2 * p + 1)) hk_lp
        exact hB_mod p k (Or.inr hk_lp) i pt hne heq
  have hC₂_band : ∀ k i,
      range (C₂ k i).disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := by
    intro k i
    by_cases hev : sepGropeShell OG k % 2 = 0
    · set q := sepGropeShell OG k / 2
      have hq : sepGropeShell OG k = 2 * q := by omega
      rw [hq, sepShellBand_even_eq]
      exact (hC₂_even_sub q k hq i).trans fun _ hx => hx.1.1
    · set q := sepGropeShell OG k / 2
      have hq : sepGropeShell OG k = 2 * q + 1 := by omega
      refine (hC₂_odd_sub_union q k hq i).trans (union_subset (union_subset (hN₀_band k) ?_) ?_)
      · intro x hx
        change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
        rw [hq, sepShellBand_odd_eq]
        exact sepEvenBand_subset_sepOddBand_left δ_out q hx.1.1
      · intro x hx
        change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
        rw [hq, sepShellBand_odd_eq]
        exact sepEvenBand_subset_sepOddBand_right δ_out q hx.1.1
  have hC₂_ext : ∀ k i, range (C₂ k i).disc.framing ⊆ OG.obstacleWExtᶜ := by
    intro k i
    by_cases hev : sepGropeShell OG k % 2 = 0
    · set q := sepGropeShell OG k / 2
      exact (hC₂_even_sub q k (by omega) i).trans fun _ hx => hx.1.2
    · obtain ⟨q, hq⟩ : ∃ q, sepGropeShell OG k = 2 * q + 1 := ⟨sepGropeShell OG k / 2, by omega⟩
      have hsub0 : range (C₂ k i).disc.framing ⊆
          range (C₀ k i).disc.framing ∪ U_even q ∪ U_even (q + 1) := by
        by_cases hq2 : q % 2 = 0
        · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
          have hk_lm : k ∈ L_minus (2 * p + 1) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            show sepGropeShell OG k = 2 * (2 * p + 1) - 1; omega
          have hk_lp : k ∈ L_plus (2 * p) := by show sepGropeShell OG k = 2 * (2 * p) + 1; omega
          rw [hC₂_mod1 p k hk_lm i]
          rintro _ ⟨pt', rfl⟩
          by_cases heq2 : (C_B p k (Or.inl (Or.inr hk_lm)) i).disc.framing pt' =
              (C₁ k i).disc.framing pt'
          · rw [heq2, hC₁_mod1 p k hk_lp i]
            by_cases heq1 : (C_A p k (Or.inr hk_lp) i).disc.framing pt' =
                (C₀ k i).disc.framing pt'
            · rw [heq1]; exact Or.inl (Or.inl ⟨pt', rfl⟩)
            · exact Or.inl (Or.inr (hA_mod p k (Or.inr hk_lp) i pt'
                (Set.disjoint_right.mp (hE_Lp (2 * p)) hk_lp) heq1))
          · exact Or.inr (hB_mod p k (Or.inl (Or.inr hk_lm)) i pt'
              (Set.disjoint_right.mp (hE_Lm (2 * p + 1)) hk_lm) heq2)
        · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
          have hk_lp : k ∈ L_plus (2 * p + 1) := by show sepGropeShell OG k = 2 * (2 * p + 1) + 1; omega
          have hk_lm : k ∈ L_minus (2 * (p + 1)) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            show sepGropeShell OG k = 2 * (2 * (p + 1)) - 1; omega
          rw [hC₂_mod3 p k hk_lp i]
          rintro _ ⟨pt', rfl⟩
          by_cases heq2 : (C_B p k (Or.inr hk_lp) i).disc.framing pt' =
              (C₁ k i).disc.framing pt'
          · rw [heq2, hC₁_mod3 (p + 1) k hk_lm i]
            by_cases heq1 : (C_A (p + 1) k (Or.inl (Or.inr hk_lm)) i).disc.framing pt' =
                (C₀ k i).disc.framing pt'
            · rw [heq1]; exact Or.inl (Or.inl ⟨pt', rfl⟩)
            · exact Or.inr (by
                simpa only [show 2 * p + 1 + 1 = 2 * (p + 1) by omega] using
                  hA_mod (p + 1) k (Or.inl (Or.inr hk_lm)) i pt'
                    (Set.disjoint_right.mp (hE_Lm (2 * (p + 1))) hk_lm) heq1)
          · exact Or.inl (Or.inr (hB_mod p k (Or.inr hk_lp) i pt'
              (Set.disjoint_right.mp (hE_Lp (2 * p + 1)) hk_lp) heq2))
      refine hsub0.trans (union_subset (union_subset (hC₀_ext k i) ?_) ?_)
      · exact fun _ hx => hx.1.2
      · exact fun _ hx => hx.1.2
  have hC₂_sub_enlarged : ∀ k i, range (C₂ k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k :=
    fun k i => cap_range_subset_enlargedNhd hBody_pw (C₂ k i) (hC₂_band k i) (hC₂_ext k i) (hC₂_openBody k i)
  have hC₂_LF : LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (C₂ j.1 j.2).disc.framing) :=
    locallyFinite_capFamily_of_subset_enlargedNhd hNsep_lf C₂ hC₂_sub_enlarged
  -- Even-even pairwise core disjointness & even balance/finiteness/triple-freeness on `C₂`
  have hC₂_even_pair : ∀ k₁ k₂, sepGropeShell OG k₁ % 2 = 0 → sepGropeShell OG k₂ % 2 = 0 →
      ∀ i₁ i₂, (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
      Disjoint (range (C₂ k₁ i₁).disc.core) (range (C₂ k₂ i₂).disc.core) := by
    intro k₁ k₂ hk₁ hk₂ i₁ i₂ hne
    obtain ⟨q₁, hq₁⟩ : ∃ q₁, sepGropeShell OG k₁ = 2 * q₁ := ⟨sepGropeShell OG k₁ / 2, by omega⟩
    obtain ⟨q₂, hq₂⟩ : ∃ q₂, sepGropeShell OG k₂ = 2 * q₂ := ⟨sepGropeShell OG k₂ / 2, by omega⟩
    by_cases hqq : q₁ = q₂
    · subst hqq
      by_cases hpar : q₁ % 2 = 0
      · obtain ⟨p, rfl⟩ : ∃ p, q₁ = 2 * p := ⟨q₁ / 2, by omega⟩
        rw [hC₂_mod0 p k₁ hq₁ i₁, hC₁_mod0 p k₁ hq₁ i₁,
            hC₂_mod0 p k₂ hq₂ i₂, hC₁_mod0 p k₂ hq₂ i₂]
        exact hA_EE p k₁ hq₁ i₁ k₂ hq₂ i₂ hne
      · obtain ⟨p, rfl⟩ : ∃ p, q₁ = 2 * p + 1 := ⟨q₁ / 2, by omega⟩
        rw [hC₂_mod2 p k₁ hq₁ i₁, hC₂_mod2 p k₂ hq₂ i₂]
        exact hB_EE p k₁ hq₁ i₁ k₂ hq₂ i₂ hne
    · exact (hU_even_disj hqq).mono
        ((C₂ k₁ i₁).disc.range_core_subset.trans (hC₂_even_sub q₁ k₁ hq₁ i₁))
        ((C₂ k₂ i₂).disc.range_core_subset.trans (hC₂_even_sub q₂ k₂ hq₂ i₂))
  have hC₂_even_fin : ∀ k, sepGropeShell OG k % 2 = 0 → ∀ i,
      {pt : ClosedD2 × ClosedD2 | pt.1 ≠ pt.2 ∧
        (C₂ k i).disc.core pt.1 = (C₂ k i).disc.core pt.2}.Finite := by
    intro k hk i
    obtain ⟨q, hq⟩ : ∃ q, sepGropeShell OG k = 2 * q := ⟨sepGropeShell OG k / 2, by omega⟩
    by_cases hpar : q % 2 = 0
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
      rw [hC₂_mod0 p k hq i, hC₁_mod0 p k hq i]; exact hA_fin p k hq i
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
      rw [hC₂_mod2 p k hq i]; exact hB_fin p k hq i
  have hC₂_even_nt : ∀ k, sepGropeShell OG k % 2 = 0 → ∀ i (x y z : ClosedD2),
      x ≠ y → x ≠ z → y ≠ z →
      (C₂ k i).disc.core x = (C₂ k i).disc.core y →
      (C₂ k i).disc.core x ≠ (C₂ k i).disc.core z := by
    intro k hk i x y z hxy hxz hyz hEq
    obtain ⟨q, hq⟩ : ∃ q, sepGropeShell OG k = 2 * q := ⟨sepGropeShell OG k / 2, by omega⟩
    by_cases hpar : q % 2 = 0
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
      rw [hC₂_mod0 p k hq i, hC₁_mod0 p k hq i] at hEq ⊢
      exact hA_nt p k hq i x y z hxy hxz hyz hEq
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
      rw [hC₂_mod2 p k hq i] at hEq ⊢
      exact hB_nt p k hq i x y z hxy hxz hyz hEq
  have hC₂_even_bal : ∀ k, sepGropeShell OG k % 2 = 0 → ∀ i,
      discSelfInterSignSum P.orient (C₂ k i).disc = 0 := by
    intro k hk i
    obtain ⟨q, hq⟩ : ∃ q, sepGropeShell OG k = 2 * q := ⟨sepGropeShell OG k / 2, by omega⟩
    by_cases hpar : q % 2 = 0
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
      rw [hC₂_mod0 p k hq i, hC₁_mod0 p k hq i]; exact hA_bal p k hq i
    · obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
      rw [hC₂_mod2 p k hq i]; exact hB_bal p k hq i
  -- Even-vs-Odd core disjointness on `C₂`
  have hC₂_evenOdd_core : ∀ k l, sepGropeShell OG k % 2 = 0 → sepGropeShell OG l % 2 = 1 →
      ∀ i j, Disjoint (range (C₂ k i).disc.core) (range (C₂ l j).disc.core) := by
    intro k l hk hl i j
    obtain ⟨q, hq⟩ : ∃ q, sepGropeShell OG k = 2 * q := ⟨sepGropeShell OG k / 2, by omega⟩
    by_cases hl_mem : l ∈ sepEvenRoundLabels OG q
    · -- `l` has shell `2*q - 1` or `2*q + 1`
      have hshell_l : (q > 0 ∧ sepGropeShell OG l = 2 * q - 1) ∨ sepGropeShell OG l = 2 * q + 1 := by
        have h1 := hl_mem.1; have h2 := hl_mem.2
        unfold sepShellFirst at h1
        unfold sepShellLast at h2
        omega
      by_cases hpar : q % 2 = 0
      · -- Pass 1 batch `p = q / 2` separated `k` and `l` in `C₁`; Pass 2 only touched `l` outside `U_even (2*p)`
        obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p := ⟨q / 2, by omega⟩
        have hkE : k ∈ E_even (2 * p) := hq
        rw [Set.disjoint_left]
        rintro x hx ⟨u, hu⟩
        have hxU : x ∈ U_even (2 * p) :=
          hC₂_even_sub (2 * p) k hq i ((C₂ k i).disc.range_core_subset hx)
        have hC₁k : C₂ k i = C₁ k i := hC₂_mod0 p k hkE i
        rw [hC₁k, hC₁_mod0 p k hkE i] at hx
        rcases hshell_l with ⟨hp0, hsl⟩ | hsl
        · -- `shell l = 4p - 1 = 4(p-1) + 3`: in Pass 2 batch `p - 1`, room `U_even (2*(p-1) + 1)`
          have hl_lm : l ∈ L_minus (2 * p) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]; exact hsl
          have hl_lp2 : l ∈ L_plus (2 * (p - 1) + 1) := by
            show sepGropeShell OG l = 2 * (2 * (p - 1) + 1) + 1; omega
          have hC₂l : C₂ l j = C_B (p - 1) l (Or.inr hl_lp2) j := hC₂_mod3 (p - 1) l hl_lp2 j
          rw [hC₂l] at hu
          let pt : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hptEq : (C_B (p - 1) l (Or.inr hl_lp2) j).disc.framing pt = (C₁ l j).disc.framing pt := by
            by_contra hne
            have hxU' : x ∈ U_even (2 * (p - 1) + 1) := by
              rw [← hu]
              exact hB_mod (p - 1) l (Or.inr hl_lp2) j pt
                (Set.disjoint_right.mp (hE_Lp (2 * (p - 1) + 1)) hl_lp2) hne
            exact Set.disjoint_left.mp (hU_even_disj (by omega)) hxU hxU'
          have hx1 : x ∈ range (C₁ l j).disc.core := ⟨u, hptEq.symm.trans hu⟩
          rw [hC₁_mod3 p l hl_lm j] at hx1
          exact Set.disjoint_left.mp
            (hA_EL p k hkE i l (Or.inl (Or.inr hl_lm)) j (Set.disjoint_right.mp (hE_Lm (2 * p)) hl_lm))
            hx hx1
        · -- `shell l = 4p + 1`: in Pass 2 batch `p`, room `U_even (2p + 1)`
          have hl_lp : l ∈ L_plus (2 * p) := hsl
          have hl_lm2 : l ∈ L_minus (2 * p + 1) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            show sepGropeShell OG l = 2 * (2 * p + 1) - 1; omega
          have hC₂l : C₂ l j = C_B p l (Or.inl (Or.inr hl_lm2)) j := hC₂_mod1 p l hl_lm2 j
          rw [hC₂l] at hu
          let pt : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hptEq : (C_B p l (Or.inl (Or.inr hl_lm2)) j).disc.framing pt = (C₁ l j).disc.framing pt := by
            by_contra hne
            have hxU' : x ∈ U_even (2 * p + 1) := by
              rw [← hu]
              exact hB_mod p l (Or.inl (Or.inr hl_lm2)) j pt
                (Set.disjoint_right.mp (hE_Lm (2 * p + 1)) hl_lm2) hne
            exact Set.disjoint_left.mp (hU_even_disj (by omega)) hxU hxU'
          have hx1 : x ∈ range (C₁ l j).disc.core := ⟨u, hptEq.symm.trans hu⟩
          rw [hC₁_mod1 p l hl_lp j] at hx1
          exact Set.disjoint_left.mp
            (hA_EL p k hkE i l (Or.inr hl_lp) j (Set.disjoint_right.mp (hE_Lp (2 * p)) hl_lp))
            hx hx1
      · -- Pass 2 batch `p = q / 2` directly separated `k` (`4p + 2`) and `l` (`4p + 1` or `4p + 3`)!
        obtain ⟨p, rfl⟩ : ∃ p, q = 2 * p + 1 := ⟨q / 2, by omega⟩
        have hkE : k ∈ E_even (2 * p + 1) := hq
        rw [hC₂_mod2 p k hkE i]
        rcases hshell_l with ⟨_, hsl⟩ | hsl
        · have hl_lm : l ∈ L_minus (2 * p + 1) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]; exact hsl
          rw [hC₂_mod1 p l hl_lm j]
          exact hB_EL p k hkE i l (Or.inl (Or.inr hl_lm)) j
            (Set.disjoint_right.mp (hE_Lm (2 * p + 1)) hl_lm)
        · have hl_lp : l ∈ L_plus (2 * p + 1) := hsl
          rw [hC₂_mod3 p l hl_lp j]
          exact hB_EL p k hkE i l (Or.inr hl_lp) j
            (Set.disjoint_right.mp (hE_Lp (2 * p + 1)) hl_lp)
    · -- `l ∉ sepEvenRoundLabels OG q`: bands are completely disjoint!
      rw [Set.disjoint_left]; intro x hx hy
      have h1 : r x ∈ sepEvenBand δ_out q :=
        (hC₂_even_sub q k hq i ((C₂ k i).disc.range_core_subset hx)).1.1
      have h2 : r x ∈ sepShellBand δ_out (sepGropeShell OG l) :=
        hC₂_band l j ((C₂ l j).disc.range_core_subset hy)
      exact Set.disjoint_left.mp (sepEvenRoundLabels_disjoint_of_notMem q l hl_mem) h1 h2
  -- Odd-vs-Odd cross-shell core disjointness on `C₂`
  have hC₂_oddCross_core : ∀ k l, sepGropeShell OG k % 2 = 1 → sepGropeShell OG l % 2 = 1 →
      sepGropeShell OG k ≠ sepGropeShell OG l →
      ∀ i j, Disjoint (range (C₂ k i).disc.core) (range (C₂ l j).disc.core) := by
    suffices haux : ∀ k l, sepGropeShell OG k % 2 = 1 → sepGropeShell OG l % 2 = 1 →
        sepGropeShell OG k < sepGropeShell OG l →
        ∀ i j, Disjoint (range (C₂ k i).disc.core) (range (C₂ l j).disc.core) by
      intro k l hk hl hne i j
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux k l hk hl hlt i j
      · exact (haux l k hl hk hgt j i).symm
    intro k l hk hl hlt i j
    set a := sepGropeShell OG k / 2
    set b := sepGropeShell OG l / 2
    have ha : sepGropeShell OG k = 2 * a + 1 := by omega
    have hb : sepGropeShell OG l = 2 * b + 1 := by omega
    by_cases hba : b = a + 1
    · -- Adjacent odd shells `2a + 1` and `2a + 3`; overlap ONLY inside `sepEvenBand (a + 1)`
      by_cases ha_par : a % 2 = 0
      · -- `a = 2p`: shells `4p + 1` and `4p + 3`, directly separated by Pass 2 batch `p`!
        set p := a / 2
        have hap : a = 2 * p := by omega
        have hk_lm : k ∈ L_minus (2 * p + 1) := by
          dsimp only [L_minus]; rw [ite_eq_right (by omega)]
          show sepGropeShell OG k = 2 * (2 * p + 1) - 1; omega
        have hl_lp : l ∈ L_plus (2 * p + 1) := by
          show sepGropeShell OG l = 2 * (2 * p + 1) + 1; omega
        rw [hC₂_mod1 p k hk_lm i, hC₂_mod3 p l hl_lp j]
        exact hB_LL p k hk_lm l hl_lp i j
      · -- `a = 2p + 1`: shells `4p + 3` and `4(p+1) + 1`, separated by Pass 1 batch `p + 1`!
        -- Their overlap lies in `sepEvenBand (2*(p+1))`, which avoids both Pass 2 rooms `2p+1` and `2p+3`!
        set p := a / 2
        have hap : a = 2 * p + 1 := by omega
        have hk_lm1 : k ∈ L_minus (2 * (p + 1)) := by
          dsimp only [L_minus]; rw [ite_eq_right (by omega)]
          show sepGropeShell OG k = 2 * (2 * (p + 1)) - 1; omega
        have hl_lp1 : l ∈ L_plus (2 * (p + 1)) := by
          show sepGropeShell OG l = 2 * (2 * (p + 1)) + 1; omega
        have hk_lp2 : k ∈ L_plus (2 * p + 1) := by
          show sepGropeShell OG k = 2 * (2 * p + 1) + 1; omega
        have hl_lm2 : l ∈ L_minus (2 * (p + 1) + 1) := by
          dsimp only [L_minus]; rw [ite_eq_right (by omega)]
          show sepGropeShell OG l = 2 * (2 * (p + 1) + 1) - 1; omega
        rw [Set.disjoint_left]
        rintro x ⟨uk, huk⟩ ⟨ul, hul⟩
        have hxk_band : r x ∈ sepOddBand δ_out a := by
          have h1 := hC₂_band k i ((C₂ k i).disc.range_core_subset ⟨uk, huk⟩)
          change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at h1
          rwa [ha, sepShellBand_odd_eq] at h1
        have hxl_band : r x ∈ sepOddBand δ_out (a + 1) := by
          have h1 := hC₂_band l j ((C₂ l j).disc.range_core_subset ⟨ul, hul⟩)
          change r x ∈ sepShellBand δ_out (sepGropeShell OG l) at h1
          rwa [hb, hba, sepShellBand_odd_eq] at h1
        have hx_even : r x ∈ sepEvenBand δ_out (2 * (p + 1)) := by
          have h1 : r x ∈ sepOddBand δ_out a ∩ sepOddBand δ_out (a + 1) := ⟨hxk_band, hxl_band⟩
          rw [sepOddBand_inter_succ_eq_even] at h1
          simpa only [show a + 1 = 2 * (p + 1) by omega] using h1
        -- Neither `k` nor `l` can be modified at `x` in Pass 2 because `x ∉ U_even (2p+1)` and `x ∉ U_even (2p+3)`!
        rw [hC₂_mod3 p k hk_lp2 i] at huk
        rw [hC₂_mod1 (p + 1) l hl_lm2 j] at hul
        let ptk : StandardHandle := (uk, ⟨0, mem_closedBall_self zero_le_one⟩)
        let ptl : StandardHandle := (ul, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEqk : (C_B p k (Or.inr hk_lp2) i).disc.framing ptk = (C₁ k i).disc.framing ptk := by
          by_contra hne
          have hU := hB_mod p k (Or.inr hk_lp2) i ptk
            (Set.disjoint_right.mp (hE_Lp (2 * p + 1)) hk_lp2) hne
          have hxU : r x ∈ sepEvenBand δ_out (2 * p + 1) := by rw [← huk]; exact hU.1.1
          exact Set.disjoint_left.mp (sepEvenBand_disjoint δ_out (by omega)) hx_even hxU
        have hEql : (C_B (p + 1) l (Or.inl (Or.inr hl_lm2)) j).disc.framing ptl =
            (C₁ l j).disc.framing ptl := by
          by_contra hne
          have hU := hB_mod (p + 1) l (Or.inl (Or.inr hl_lm2)) j ptl
            (Set.disjoint_right.mp (hE_Lm (2 * (p + 1) + 1)) hl_lm2) hne
          have hxU : r x ∈ sepEvenBand δ_out (2 * (p + 1) + 1) := by rw [← hul]; exact hU.1.1
          exact Set.disjoint_left.mp (sepEvenBand_disjoint δ_out (by omega)) hx_even hxU
        have hx1k : x ∈ range (C₁ k i).disc.core := ⟨uk, hEqk.symm.trans huk⟩
        have hx1l : x ∈ range (C₁ l j).disc.core := ⟨ul, hEql.symm.trans hul⟩
        rw [hC₁_mod3 (p + 1) k hk_lm1 i] at hx1k
        rw [hC₁_mod1 (p + 1) l hl_lp1 j] at hx1l
        exact Set.disjoint_left.mp (hA_LL (p + 1) k hk_lm1 l hl_lp1 i j) hx1k hx1l
    · -- Non-adjacent odd shells: `sepShellBand`s are completely disjoint!
      have hfar : sepShellLast (sepGropeShell OG k) < sepShellFirst (sepGropeShell OG l) := by
        unfold sepShellLast sepShellFirst; omega
      rw [Set.disjoint_left]; intro x hxk hxl
      exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out hfar)
        (hC₂_band k i ((C₂ k i).disc.range_core_subset hxk))
        (hC₂_band l j ((C₂ l j).disc.range_core_subset hxl))

  -- ### Thinning Step A: Cross-Parity Full-Frame Separation (`C₂ → C₃`)
  obtain ⟨C₃, hC₃_eoFrame, hC₃_LF, hC₃_sub, hC₃_open, hC₃_coreMap, hC₃_core, _hC₃_coll⟩ :=
    sepV3_thinEvenOdd_of_coreClear hBody_pw C₂ hC₂_LF hC₂_openBody hC₂_evenOdd_core
  -- Closed total full-frame output `Z₀` of all even caps in `C₃`
  let Z₀ : Set M := ⋃ k : {k : OG.κ // sepGropeShell OG k % 2 = 0},
    ⋃ i : Height2CapIndex (G_W k.1), range (C₃ k.1 i).disc.framing
  have hZ₀_closed : IsClosed Z₀ :=
    sepEvenOutput_isClosed (sepEnlargedNhd OG N₀ G_W) hNsep_lf (fun k i => C₃ k.1 i)
      (fun k i => (hC₃_sub k.1 i).trans (hC₂_sub_enlarged k.1 i))

  -- ### Thinning Step B: Odd Mod-4 Full-Frame Separation (`C₃_odd → C₄_odd`)
  let J_odd := Σ k : {k : OG.κ // sepGropeShell OG k % 2 = 1}, Height2CapIndex (G_W k.1)
  let b_odd (j : J_odd) := height2CapBoundary (G_W j.1.1) j.2
  let F_odd (j : J_odd) : SmoothCap4D (b_odd j) := C₃ j.1.1 j.2
  have hF_odd_LF : LocallyFinite (fun j : J_odd => range (F_odd j).disc.framing) := by
    have hinj : Injective (fun j : J_odd => (⟨j.1.1, j.2⟩ : Σ k, Height2CapIndex (G_W k))) := by
      rintro ⟨⟨k₁, hk₁⟩, i₁⟩ ⟨⟨k₂, hk₂⟩, i₂⟩ h
      have hk : k₁ = k₂ := congrArg Sigma.fst h
      subst hk
      have hi : i₁ = i₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst hi; rfl
    exact hC₃_LF.comp_injective hinj
  let S_odd : Set J_odd := {j | (sepGropeShell OG j.1.1 / 2) % 2 = 0}
  have hOdd_pair_coreBdy : ∀ j₁ ∈ S_odd, ∀ j₂ ∉ S_odd,
      Disjoint (range (F_odd j₁).disc.core ∪ range (b_odd j₁).map)
        (range (F_odd j₂).disc.core ∪ range (b_odd j₂).map) := by
    intro j₁ hj₁ j₂ hj₂
    have hsh_ne : sepGropeShell OG j₁.1.1 ≠ sepGropeShell OG j₂.1.1 := by
      intro hEq
      have h1 : (sepGropeShell OG j₁.1.1 / 2) % 2 = 0 := hj₁
      have h2 : (sepGropeShell OG j₂.1.1 / 2) % 2 ≠ 0 := hj₂
      rw [hEq] at h1; exact h2 h1
    have hkne : j₁.1.1 ≠ j₂.1.1 := fun h => hsh_ne (by rw [h])
    have hCore : Disjoint (range (F_odd j₁).disc.core) (range (F_odd j₂).disc.core) := by
      have h1 : range (F_odd j₁).disc.core = range (C₂ j₁.1.1 j₁.2).disc.core :=
        congrArg range (funext (hC₃_core j₁.1.1 j₁.2))
      have h2 : range (F_odd j₂).disc.core = range (C₂ j₂.1.1 j₂.2).disc.core :=
        congrArg range (funext (hC₃_core j₂.1.1 j₂.2))
      rw [h1, h2]
      exact hC₂_oddCross_core j₁.1.1 j₂.1.1 j₁.1.2 j₂.1.2 hsh_ne j₁.2 j₂.2
    have hB1 := height2CapBoundary_subset_body (G_W j₁.1.1) j₁.2
    have hB2 := height2CapBoundary_subset_body (G_W j₂.1.1) j₂.2
    have hF1_B2 := cap_range_disjoint_foreign_body hBody_pw (F_odd j₁)
      (fun l => (hC₂_openBody j₁.1.1 j₁.2 l).mono_left (hC₃_open j₁.1.1 j₁.2)) hkne
    have hF2_B1 := cap_range_disjoint_foreign_body hBody_pw (F_odd j₂)
      (fun l => (hC₂_openBody j₂.1.1 j₂.2 l).mono_left (hC₃_open j₂.1.1 j₂.2)) hkne.symm
    exact (Disjoint.union_right hCore (hF1_B2.mono (F_odd j₁).disc.range_core_subset hB2)).union_left
      (Disjoint.union_right (hF2_B1.mono (F_odd j₂).disc.range_core_subset hB1).symm
        ((hBody_pw hkne).mono hB1 hB2))
  obtain ⟨C₄_odd, hC₄_part, _hC₄_LF, hC₄_sub, hC₄_open, hC₄_coreMap, hC₄_core, _hC₄_coll⟩ :=
    sepFamily_thinAcrossPartition b_odd F_odd hF_odd_LF S_odd hOdd_pair_coreBdy
  -- ALL distinct odd shells in `C₄_odd` now have pairwise disjoint FULL framings!
  have hC₄_crossFrame : ∀ (j₁ j₂ : J_odd),
      sepGropeShell OG j₁.1.1 ≠ sepGropeShell OG j₂.1.1 →
      Disjoint (range (C₄_odd j₁).disc.framing) (range (C₄_odd j₂).disc.framing) := by
    intro j₁ j₂ hne
    set q₁ := sepGropeShell OG j₁.1.1 / 2
    set q₂ := sepGropeShell OG j₂.1.1 / 2
    have hq₁ : sepGropeShell OG j₁.1.1 = 2 * q₁ + 1 := by have := j₁.1.2; omega
    have hq₂ : sepGropeShell OG j₂.1.1 = 2 * q₂ + 1 := by have := j₂.1.2; omega
    by_cases hpar : q₁ % 2 = q₂ % 2
    · -- Same parity and `q₁ ≠ q₂` implies `|q₁ - q₂| ≥ 2`, so odd bands are disjoint!
      have hqne : q₁ ≠ q₂ := by omega
      have hsub1 : range (C₄_odd j₁).disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG j₁.1.1) :=
        (hC₄_sub j₁).trans ((hC₃_sub j₁.1.1 j₁.2).trans (hC₂_band j₁.1.1 j₁.2))
      have hsub2 : range (C₄_odd j₂).disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG j₂.1.1) :=
        (hC₄_sub j₂).trans ((hC₃_sub j₂.1.1 j₂.2).trans (hC₂_band j₂.1.1 j₂.2))
      rcases lt_or_gt_of_ne hqne with hlt | hgt
      · have hfar : sepShellLast (sepGropeShell OG j₁.1.1) < sepShellFirst (sepGropeShell OG j₂.1.1) := by
          unfold sepShellLast sepShellFirst; omega
        rw [Set.disjoint_left]; intro x hx1 hx2
        exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out hfar) (hsub1 hx1) (hsub2 hx2)
      · have hfar : sepShellLast (sepGropeShell OG j₂.1.1) < sepShellFirst (sepGropeShell OG j₁.1.1) := by
          unfold sepShellLast sepShellFirst; omega
        rw [Set.disjoint_left]; intro x hx1 hx2
        exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out hfar) (hsub2 hx2) (hsub1 hx1)
    · -- Opposite parity: directly separated by `hC₄_part`!
      by_cases hj₁ : q₁ % 2 = 0
      · exact hC₄_part j₁ hj₁ j₂ (by change q₂ % 2 ≠ 0; omega)
      · exact (hC₄_part j₂ (by change q₂ % 2 = 0; omega) j₁ hj₁).symm

  -- ### Pass 3 (Round 1): Pairwise Disjoint Odd Rooms `V_odd q` and All Odd Shells in Parallel
  let E_odd (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q + 1}
  have hE_odd_fin (q : ℕ) : (E_odd q).Finite := sepGropeShell_fiber_finite hGW_sub hNlf (2 * q + 1)
  let A_odd_item (k : OG.κ) : Set M :=
    if hk : sepGropeShell OG k % 2 = 1 then
      extCoreBody (G_W k) ∪ ⋃ i : Height2CapIndex (G_W k), range (C₄_odd ⟨⟨k, hk⟩, i⟩).disc.framing
    else ∅
  let A_odd (q : ℕ) : Set M := sepOddCarrier OG A_odd_item q
  have hA_item_cpt (k : OG.κ) : IsCompact (A_odd_item k) := by
    dsimp only [A_odd_item]; split_ifs
    · exact (isCompact_extCoreBody (G_W k)).union
        (isCompact_iUnion fun i => isCompact_range (C₄_odd _).disc.framing.continuous)
    · exact isCompact_empty
  have hA_item_sub (k : OG.κ) : A_odd_item k ⊆ sepEnlargedNhd OG N₀ G_W k := by
    dsimp only [A_odd_item]; split_ifs with hk
    · refine union_subset
        ((extCoreBody_subset_interior_N0 hGW_int k).trans (interior_subset.trans subset_union_left)) ?_
      exact iUnion_subset fun i => (hC₄_sub ⟨⟨k, hk⟩, i⟩).trans
        ((hC₃_sub k i).trans (hC₂_sub_enlarged k i))
    · exact empty_subset _
  obtain ⟨hA_odd_cpt, hA_odd_LF⟩ :=
    sepOddCarrier_compact_lf hGW_sub hNlf A_odd_item hA_item_cpt (hNsep_lf.subset hA_item_sub)
  let U_odd (q : ℕ) : Set M :=
    (r ⁻¹' sepOddBand δ_out q ∩ OG.obstacleWExtᶜ) \ ((ForeignBodies (E_odd q) ∪ AllDuals) ∪ Z₀)
  have hU_odd_open (q : ℕ) : IsOpen (U_odd q) :=
    (((isOpen_sepOddBand δ_out q).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff
      (((hForeign_closed (E_odd q)).union hAllDuals_closed).union hZ₀_closed)
  have hA_odd_sub_U (q : ℕ) : A_odd q ⊆ U_odd q := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨⟨k, hk_eq⟩, hxk⟩
    have hk_odd : sepGropeShell OG k % 2 = 1 := by omega
    dsimp only [A_odd_item] at hxk
    rw [dite_eq_left hk_odd] at hxk
    have hkE : k ∈ E_odd q := hk_eq
    rcases hxk with hCore | hCap
    · -- `x ∈ extCoreBody (G_W k)`
      have hBand : r x ∈ sepOddBand δ_out q := by
        have h1 := hN₀_band k (interior_subset (extCoreBody_subset_interior_N0 hGW_int k hCore))
        change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at h1
        rwa [hk_eq, sepShellBand_odd_eq] at h1
      refine ⟨⟨hBand, Set.disjoint_left.mp
        (extCoreBody_disjoint_obstacleWExt hN₀_disj hN₀_outer hN₀_other hGW_sub k) hCore⟩, ?_⟩
      rintro ((hF | hD) | hZ)
      · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
        have hkl : k ≠ l := fun h => hl (h ▸ hkE)
        exact Set.disjoint_left.mp (extCoreBody_disjoint_foreign_body hBody_pw hkl) hCore hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (extCoreBody_disjoint_dual Q k l) hCore hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hl_ev⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨j, hxj⟩
        have hlk : l ≠ k := fun h => by subst h; omega
        have hdisj := cap_range_disjoint_foreign_body hBody_pw (C₃ l j)
          (fun m => (hC₂_openBody l j m).mono_left (hC₃_open l j)) hlk
        exact Set.disjoint_left.mp hdisj hxj (extCoreBody_subset_bodyCarrier (G_W k) hCore)
    · -- `x ∈ range (C₄_odd ⟨⟨k, hk_odd⟩, i⟩).disc.framing`
      rcases mem_iUnion.mp hCap with ⟨i, hxi⟩
      have hxi3 : x ∈ range (C₃ k i).disc.framing := hC₄_sub ⟨⟨k, hk_odd⟩, i⟩ hxi
      have hxi2 : x ∈ range (C₂ k i).disc.framing := hC₃_sub k i hxi3
      have hBand : r x ∈ sepOddBand δ_out q := by
        have h1 := hC₂_band k i hxi2
        change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at h1
        rwa [hk_eq, sepShellBand_odd_eq] at h1
      refine ⟨⟨hBand, hC₂_ext k i hxi2⟩, ?_⟩
      rintro ((hF | hD) | hZ)
      · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
        have hkl : k ≠ l := fun h => hl (h ▸ hkE)
        exact Set.disjoint_left.mp
          (cap_range_disjoint_foreign_body hBody_pw (C₂ k i) (hC₂_openBody k i) hkl) hxi2 hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (hC₂_dual k i l) hxi2 hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hl_ev⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨j, hxj⟩
        exact Set.disjoint_left.mp (hC₃_eoFrame l k hl_ev hk_odd j i) hxj hxi3
  have hA_odd_pw : Pairwise (fun q q' => Disjoint (A_odd q) (A_odd q')) := by
    intro q q' hqq'
    rw [Set.disjoint_left]
    intro x hxq hxq'
    rcases mem_iUnion.mp hxq with ⟨⟨k, hk_eq⟩, hxk⟩
    rcases mem_iUnion.mp hxq' with ⟨⟨l, hl_eq⟩, hxl⟩
    have hk_odd : sepGropeShell OG k % 2 = 1 := by omega
    have hl_odd : sepGropeShell OG l % 2 = 1 := by omega
    have hsh_ne : sepGropeShell OG k ≠ sepGropeShell OG l := by omega
    have hkl : k ≠ l := fun h => hsh_ne (by rw [h])
    dsimp only [A_odd_item] at hxk hxl
    rw [dite_eq_left hk_odd] at hxk
    rw [dite_eq_left hl_odd] at hxl
    rcases hxk with hCoreK | hCapK <;> rcases hxl with hCoreL | hCapL
    · exact Set.disjoint_left.mp (extCoreBody_disjoint_foreign_body hBody_pw hkl)
        hCoreK (extCoreBody_subset_bodyCarrier (G_W l) hCoreL)
    · rcases mem_iUnion.mp hCapL with ⟨j, hxj⟩
      have hdisj := cap_range_disjoint_foreign_body hBody_pw (C₂ l j) (hC₂_openBody l j) hkl.symm
      exact Set.disjoint_left.mp hdisj (hC₃_sub l j (hC₄_sub ⟨⟨l, hl_odd⟩, j⟩ hxj))
        (extCoreBody_subset_bodyCarrier (G_W k) hCoreK)
    · rcases mem_iUnion.mp hCapK with ⟨i, hxi⟩
      have hdisj := cap_range_disjoint_foreign_body hBody_pw (C₂ k i) (hC₂_openBody k i) hkl
      exact Set.disjoint_left.mp hdisj (hC₃_sub k i (hC₄_sub ⟨⟨k, hk_odd⟩, i⟩ hxi))
        (extCoreBody_subset_bodyCarrier (G_W l) hCoreL)
    · rcases mem_iUnion.mp hCapK with ⟨i, hxi⟩
      rcases mem_iUnion.mp hCapL with ⟨j, hxj⟩
      exact Set.disjoint_left.mp (hC₄_crossFrame ⟨⟨k, hk_odd⟩, i⟩ ⟨⟨l, hl_odd⟩, j⟩ hsh_ne) hxi hxj
  obtain ⟨V_odd, hV_open, hA_sub_V, hV_sub_U, hV_pw⟩ :=
    sepLocallyFinite_disjointOpen A_odd U_odd hA_odd_cpt hA_odd_LF hA_odd_pw hU_odd_open hA_odd_sub_U
  -- Run `V2AssemblyLocalBatchSepHyp` in parallel on every odd shell `2q + 1` inside `V_odd q`!
  have hPass3_ex : ∀ q : ℕ,
      ∃ C_O : ∀ k : OG.κ, k ∈ E_odd q ∪ ∅ ∪ ∅ →
          ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k (hk : k ∈ E_odd q) i,
          range (C_O k (Or.inl (Or.inl hk)) i).disc.framing ⊆ V_odd q) ∧
        (∀ k hk i l,
          Disjoint ((C_O k hk i).disc.framing '' {pt : StandardHandle | (pt.1 : Euc2) ∈ OpenD2})
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k hk i l,
          Disjoint (range (C_O k hk i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ k₁ (hk₁ : k₁ ∈ E_odd q) i₁ k₂ (hk₂ : k₂ ∈ E_odd q) i₂,
          (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C_O k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C_O k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
        (∀ k hk i (x y : ClosedD2), x ≠ y →
          (C_O k hk i).disc.core x = (C_O k hk i).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_O k hk i).disc)
            (discCoreMap4D (C_O k hk i).disc) x.1 y.1 ≠ 0) ∧
        (∀ k (hk : k ∈ E_odd q) i,
          {pt : ClosedD2 × ClosedD2 | pt.1 ≠ pt.2 ∧
            (C_O k (Or.inl (Or.inl hk)) i).disc.core pt.1 =
            (C_O k (Or.inl (Or.inl hk)) i).disc.core pt.2}.Finite) ∧
        (∀ k (hk : k ∈ E_odd q) i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (C_O k (Or.inl (Or.inl hk)) i).disc.core x =
            (C_O k (Or.inl (Or.inl hk)) i).disc.core y →
          (C_O k (Or.inl (Or.inl hk)) i).disc.core x ≠
            (C_O k (Or.inl (Or.inl hk)) i).disc.core z) ∧
        (∀ k (hk : k ∈ E_odd q) i,
          discSelfInterSignSum P.orient (C_O k (Or.inl (Or.inl hk)) i).disc = 0) := by
    intro q
    have hmem_odd : ∀ k, k ∈ E_odd q ∪ ∅ ∪ ∅ → sepGropeShell OG k % 2 = 1 := by
      rintro k ((hk | h) | h)
      · change sepGropeShell OG k = 2 * q + 1 at hk; omega
      · exact h.elim
      · exact h.elim
    obtain ⟨C_O, hO_sub, _, _, hO_open, hO_dual, hO_EE, _, _, hO_self, hO_fin, hO_nt, hO_bal⟩ :=
      hBatch OG N₀ G_W Q hBody_pw (E_odd q) ∅ ∅
        (hE_odd_fin q) finite_empty finite_empty
        (disjoint_empty _) (disjoint_empty _) (disjoint_empty _)
        (V_odd q) (hV_open q)
        (Set.disjoint_left.mpr fun _ hx hobs => (hV_sub_U q hx).1.2 hobs)
        (fun l => Set.disjoint_left.mpr fun _ hx hd =>
          (hV_sub_U q hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))))
        (fun l hl => Set.disjoint_left.mpr fun _ hx hb =>
          (hV_sub_U q hx).2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩))))
        (fun k hk x hx => hA_sub_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, by
          dsimp only [A_odd_item]
          have hko : sepGropeShell OG k % 2 = 1 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          rw [dite_eq_left hko]; exact Or.inl hx⟩))
        (fun k hk i => C₄_odd ⟨⟨k, hmem_odd k hk⟩, i⟩)
        (fun k hk i x hx => hA_sub_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, by
          dsimp only [A_odd_item]
          have hko : sepGropeShell OG k % 2 = 1 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          rw [dite_eq_left hko]; exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)⟩))
        (fun k hk i l => (hC₂_openBody k i l).mono_left
          ((hC₄_open ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC₃_open k i)))
        (fun k hk i l => (hC₂_dual k i l).mono_left
          ((hC₄_sub ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC₃_sub k i)))
        (fun k hk i x y hxy hEq => by
          have hMap : discCoreMap4D (C₄_odd ⟨⟨k, hmem_odd k hk⟩, i⟩).disc = discCoreMap4D (C₂ k i).disc :=
            (hC₄_coreMap ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC₃_coreMap k i)
          have hEq2 : (C₂ k i).disc.core x = (C₂ k i).disc.core y := by
            rw [← hC₃_core k i x, ← hC₃_core k i y]
            exact (hC₄_core ⟨⟨k, hmem_odd k hk⟩, i⟩ x).symm.trans
              (hEq.trans (hC₄_core ⟨⟨k, hmem_odd k hk⟩, i⟩ y))
          rw [hMap]
          exact hC₂_self k i x y hxy hEq2)
        (fun _ hk₁ => hk₁.elim)
    exact ⟨C_O, hO_sub, hO_open, hO_dual, hO_EE, hO_self, hO_fin, hO_nt, hO_bal⟩
  choose C_O hO_sub hO_openBody hO_dual hO_EE hO_self hO_fin hO_nt hO_bal using hPass3_ex

  -- ### Final Packaging into `V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)`
  let C_final : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 2 = 0 then
        C₃ k i
      else
        C_O (sepGropeShell OG k / 2) k
          (Or.inl (Or.inl (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega))) i
  refine ⟨sepEnlargedNhd OG N₀ G_W, ?_⟩
  apply sepBalancedCaps_of_local_surgery Q hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other
    hBody_pw hInner_GW hNlf C_final
  · -- `hBand`: open interior in `r ⁻¹' sepShellBand δ_out (sepGropeShell OG k)`
    intro k i x hx
    dsimp only [C_final] at hx
    split_ifs at hx with h0
    · exact hC₂_band k i (hC₃_sub k i (image_subset_range _ _ hx))
    · set q := sepGropeShell OG k / 2
      have hq : sepGropeShell OG k = 2 * q + 1 := by omega
      have hxV : x ∈ V_odd q := hO_sub q k hq i (image_subset_range _ _ hx)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [hq, sepShellBand_odd_eq]
      exact (hV_sub_U q hxV).1.1
  · -- `hExt`: open interior in `OG.obstacleWExtᶜ`
    intro k i x hx
    dsimp only [C_final] at hx
    split_ifs at hx with h0
    · exact hC₂_ext k i (hC₃_sub k i (image_subset_range _ _ hx))
    · set q := sepGropeShell OG k / 2
      have hq : sepGropeShell OG k = 2 * q + 1 := by omega
      exact (hV_sub_U q (hO_sub q k hq i (image_subset_range _ _ hx))).1.2
  · -- `hOpen`: open interior disjoint from every body
    intro k i l
    dsimp only [C_final]; split_ifs with h0
    · exact (hC₂_openBody k i l).mono_left (hC₃_open k i)
    · exact hO_openBody _ _ _ _ _
  · -- `hDual`: open interior disjoint from every dual
    intro k i l
    dsimp only [C_final]; split_ifs with h0
    · exact (hC₂_dual k i l).mono_left ((image_subset_range _ _).trans (hC₃_sub k i))
    · exact (hO_dual _ _ _ _ _).mono_left (image_subset_range _ _)
  · -- `hNear`: pairwise core disjointness (in fact global for ALL `j ≠ j'`)
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne _ _
    dsimp only [C_final]
    by_cases h1 : sepGropeShell OG k₁ % 2 = 0 <;> by_cases h2 : sepGropeShell OG k₂ % 2 = 0
    · rw [dite_eq_left h1, dite_eq_left h2]
      have hr1 : range (C₃ k₁ i₁).disc.core = range (C₂ k₁ i₁).disc.core :=
        congrArg range (funext (hC₃_core k₁ i₁))
      have hr2 : range (C₃ k₂ i₂).disc.core = range (C₂ k₂ i₂).disc.core :=
        congrArg range (funext (hC₃_core k₂ i₂))
      rw [hr1, hr2]
      exact hC₂_even_pair k₁ k₂ h1 h2 i₁ i₂ hne
    · rw [dite_eq_left h1, dite_eq_right h2]
      set q₂ := sepGropeShell OG k₂ / 2
      have hq₂ : sepGropeShell OG k₂ = 2 * q₂ + 1 := by omega
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hxZ : x ∈ Z₀ :=
        mem_iUnion.mpr ⟨⟨k₁, h1⟩, mem_iUnion.mpr ⟨i₁, (C₃ k₁ i₁).disc.range_core_subset hx1⟩⟩
      have hxV : x ∈ V_odd q₂ :=
        hO_sub q₂ k₂ hq₂ i₂ ((C_O q₂ k₂ (Or.inl (Or.inl hq₂)) i₂).disc.range_core_subset hx2)
      exact (hV_sub_U q₂ hxV).2 (Or.inr hxZ)
    · rw [dite_eq_right h1, dite_eq_left h2]
      set q₁ := sepGropeShell OG k₁ / 2
      have hq₁ : sepGropeShell OG k₁ = 2 * q₁ + 1 := by omega
      rw [Set.disjoint_left]; intro x hx1 hx2
      have hxZ : x ∈ Z₀ :=
        mem_iUnion.mpr ⟨⟨k₂, h2⟩, mem_iUnion.mpr ⟨i₂, (C₃ k₂ i₂).disc.range_core_subset hx2⟩⟩
      have hxV : x ∈ V_odd q₁ :=
        hO_sub q₁ k₁ hq₁ i₁ ((C_O q₁ k₁ (Or.inl (Or.inl hq₁)) i₁).disc.range_core_subset hx1)
      exact (hV_sub_U q₁ hxV).2 (Or.inr hxZ)
    · rw [dite_eq_right h1, dite_eq_right h2]
      obtain ⟨q₁, hq₁⟩ : ∃ q₁, sepGropeShell OG k₁ = 2 * q₁ + 1 := ⟨sepGropeShell OG k₁ / 2, by omega⟩
      obtain ⟨q₂, hq₂⟩ : ∃ q₂, sepGropeShell OG k₂ = 2 * q₂ + 1 := ⟨sepGropeShell OG k₂ / 2, by omega⟩
      have hCO_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
          a = b → C_O a k ha i = C_O b k hb i := by
        rintro a b k ha hb i rfl; rfl
      have hEq1 : C_O (sepGropeShell OG k₁ / 2) k₁
          (Or.inl (Or.inl (show sepGropeShell OG k₁ = 2 * (sepGropeShell OG k₁ / 2) + 1 by omega))) i₁ =
          C_O q₁ k₁ (Or.inl (Or.inl hq₁)) i₁ := hCO_eq (by omega)
      have hEq2 : C_O (sepGropeShell OG k₂ / 2) k₂
          (Or.inl (Or.inl (show sepGropeShell OG k₂ = 2 * (sepGropeShell OG k₂ / 2) + 1 by omega))) i₂ =
          C_O q₂ k₂ (Or.inl (Or.inl hq₂)) i₂ := hCO_eq (by omega)
      rw [hEq1, hEq2]
      by_cases hqq : q₁ = q₂
      · subst hqq
        exact hO_EE q₁ k₁ hq₁ i₁ k₂ hq₂ i₂ hne
      · exact (hV_pw hqq).mono
          ((C_O q₁ k₁ (Or.inl (Or.inl hq₁)) i₁).disc.range_core_subset.trans (hO_sub q₁ k₁ hq₁ i₁))
          ((C_O q₂ k₂ (Or.inl (Or.inl hq₂)) i₂).disc.range_core_subset.trans (hO_sub q₂ k₂ hq₂ i₂))
  · -- `hSign`
    intro k i u v huv hEq
    dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hC₃_coreMap k i]
      rw [hC₃_core k i u, hC₃_core k i v] at hEq
      exact hC₂_self k i u v huv hEq
    · exact hO_self _ _ _ _ _ _ huv hEq
  · -- `hFin`
    intro k i
    dsimp only [C_final]; split_ifs with h0
    · simpa only [hC₃_core] using hC₂_even_fin k h0 i
    · exact hO_fin (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega) i
  · -- `hTriple`
    intro k i x y z hxy hxz hyz hEq
    dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hC₃_core k i x, hC₃_core k i y] at hEq
      rw [hC₃_core k i x, hC₃_core k i z]
      exact hC₂_even_nt k h0 i x y z hxy hxz hyz hEq
    · exact hO_nt (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega) i x y z hxy hxz hyz hEq
  · -- `hBal`
    intro k i
    dsimp only [C_final]; split_ifs with h0
    · have he : (fun u : Euc2 => (C₃ k i).disc.extMap (euc2ProdToEuc4 (u, 0))) =
          fun u : Euc2 => (C₂ k i).disc.extMap (euc2ProdToEuc4 (u, 0)) := hC₃_coreMap k i
      unfold discSelfInterSignSum selfInterSignSum4D
      rw [he]
      exact hC₂_even_bal k h0 i
    · exact hO_bal (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega) i

end GlobalTwoRoundScheduler

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_v2Assembly_p1b_sep_of_localBatch
