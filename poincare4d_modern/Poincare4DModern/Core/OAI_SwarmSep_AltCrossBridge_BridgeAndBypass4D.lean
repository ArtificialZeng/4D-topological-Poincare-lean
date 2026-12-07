import Poincare4DModern.Core.OAI_SwarmSep_AltCrossBridge_SplitDual4D
import Poincare4DModern.Core.OAI_SwarmSep_AltBdyTwist_SingleGrope4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_GlobalSep4D
import Poincare4DModern.Core.OAI_SwarmSep_ThinBodyHandoff4D
import Poincare4DModern.Core.OAIPreparedGeometricTowerAssemblyV3_4D

/-!
# AltCrossBridge (Part 4) — Direct Bridges (`AltBdyTwist` + `CrossShell`), Structured 2-Round Repair & Direct Frozen `hP1B_v3` Bypasses

Connects AGY #23 v3 (`OAI_SwarmSep_AltBdyTwist_SingleGrope4D`, 10/10 gated) and AGY #24 v2
(`OAI_SwarmSep_CrossShell_GlobalSep4D`, 9/9 gated) together with our AGY #47 obstruction,
exterior-dual, and split-dual modules (`Obstructions4D`, `ExteriorDual4D`, `SplitDual4D`),
providing:

1. **Part 1 — Exact Step A Bridge (`AltBdyTwist` → `SwarmSepSingleGropeBalancedCaps`)**:
   - `AltCrossWithinStage2BodyClearHyp Q k`: isolates the exact single remaining gap between AGY #23 v3's
     unconditional `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` (which already achieves
     pairwise core disjointness, `discSelfInterSignSum = 0`, `stage1.thickening` clearance, foreign-body
     clearance, and full `Q.dual` clearance) and `SwarmSepSingleGropeBalancedCaps Q k` — namely clearing
     the own Stage-2 bodies `stage2A h` and `stage2B h` on `OpenD2` after boundary pushoff.
   - `altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear`: chains AGY #23 v3's unconditional
     flagship + `AltCrossWithinStage2BodyClearHyp Q k` into `Nonempty (SwarmSepSingleGropeBalancedCaps Q k)`.

2. **Part 2 — Direct Step B Bridges (`AltBdyTwist` + `CrossShell_GlobalSep4D` → `P1BHeight2CoreCapSeparationV3_v2` & Frozen `hP1B_v3`)**:
   - `altCross_p1b_sep_v2_of_altBdy_and_threePass`: wires AGY #23 v3 directly into AGY #24 v2's habitable
     three-pass mod-4 scheduler (`swarm_crossShell_p1b_sep_v2_of_singleGrope`) to yield literal
     `Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3_v2`.
   - `altCross_hP1B_v3_of_altBdy_and_threePass`: chains directly into literal frozen
     `Poincare4DModern.Core.hP1B_v3`.
   - `altCross_v3BalancedCoreCaps_v2_of_altBdy_and_isolatedCrossings`: wires AGY #23 v3 directly into
     AGY #24 v2's infinite-shell multi-crossing elimination engine
     (`swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings`).

3. **Part 3 — Repaired Habitable 2-Round Structured Even-Only Seam (`AltCrossStructuredEvenOnlySepHyp`)**:
   - In `OAI_SwarmSep_AltCrossBridge_Obstructions4D`, we unconditionally refuted AGY #24's arbitrary-`Z_fix`
     two-round seams (`CrossShellEvenOnlyCoreSepHyp Q` and `CrossShellEvenOnlyBalancedSepHyp Q`) via a
     codimension-0 handle `S¹`-crush neighborhood `Z_fix = Vᶜ`.
   - Here we surgically repair AGY #24's two-round seam into `AltCrossStructuredEvenOnlySepHyp Q`,
     replacing arbitrary closed `Z_fix` with an explicit FINITE set `O` (`Disjoint E O`) of foreign
     balanced smooth 2-disk caps `F` (codimension-2 cap cores!), and prove:
     * `altCross_v3BalancedCoreCaps_v2_of_structuredEvenOnly`
     * `altCross_p1b_sep_v2_of_altBdy_and_structuredEvenOnly`
     * `altCross_hP1B_v3_of_altBdy_and_structuredEvenOnly`

4. **Part 4 — Direct Frozen `hP1B_v3` Bypass Routes (Mission #2)**:
   - `altCross_hP1B_v3_of_preparedTower_direct`: proves literal frozen `Poincare4DModern.Core.hP1B_v3`
     directly via `OAIPreparedGeometricTowerAssemblyV3_4D.hP1B_v3_of_preparedGeometricTowerAssembly`,
     bypassing the over-constrained `V3BalancedCoreCaps_v2.cap_dual` and fixed-Stage-2-body requirements.
   - `altCross_hP1B_v3_of_thinBody_altCross`: chains `ThinBodyHandoff4D.hP1B_v3_of_thinBody_v2` with
     AGY #23 v3 + AGY #24 v2 directly on the radially thinned handoff `(G_W_thin, Q_thin)` (where
     original prepared caps and Stage-1 linking annuli lie strictly inside `sepSurgeryOpen Q_thin k`).
   - `altCross_frontier4_diagnostic_summary`: packages the unconditional 2-round arbitrary-`Z_fix`
     refutations (`¬ CrossShellEvenOnlyCoreSepHyp Q ∧ ¬ CrossShellEvenOnlyBalancedSepHyp Q`) together
     with the direct frozen `hP1B_v3` bypass route.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Private Radial-Band & Body-Carrier Helpers -/

section PrivateHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma ac_sepEvenBand_disjoint (δ : ControlRadius) {q q' : ℕ} (hqq' : q ≠ q') :
    Disjoint (sepEvenBand δ q) (sepEvenBand δ q') :=
  (sepEvenBand_pairwise_disjoint_closure δ hqq').mono subset_closure subset_closure

private lemma ac_sepShellBand_even_eq (δ : ControlRadius) (q : ℕ) :
    sepShellBand δ (2 * q) = sepEvenBand δ q := by
  have h0 : (2 * q) % 2 = 0 := by omega
  have h1 : (2 * q) / 2 = q := by omega
  simp only [sepShellBand, h0, ↓reduceIte, h1]

private lemma ac_sepShellBand_odd_eq (δ : ControlRadius) (q : ℕ) :
    sepShellBand δ (2 * q + 1) = sepOddBand δ q := by
  have h0 : (2 * q + 1) % 2 ≠ 0 := by omega
  have h1 : (2 * q + 1) / 2 = q := by omega
  simp only [sepShellBand, ite_eq_right h0, h1]

private lemma ac_coreMap_balance_eq
    {K : Set M} {b : FramedDiskBoundary M K}
    (orient : SmoothOrientation4D M) {C₁ C₂ : SmoothCap4D b}
    (hMap : discCoreMap4D C₁.disc = discCoreMap4D C₂.disc) :
    discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₂.disc := by
  have he : (fun u : Euc2 => C₁.disc.extMap (euc2ProdToEuc4 (u, 0))) =
      fun u : Euc2 => C₂.disc.extMap (euc2ProdToEuc4 (u, 0)) := hMap
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [he]

private lemma ac_cap_range_disjoint_foreign_body
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    [SecondCountableTopology M]
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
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

private lemma ac_cap_range_subset_enlargedNhd
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    [SecondCountableTopology M]
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (hBody : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    {k : OG.κ} {i : Height2CapIndex (G_W k)}
    (C : SmoothCap4D (height2CapBoundary (G_W k) i))
    (hBand : range C.disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k))
    (hExt : range C.disc.framing ⊆ OG.obstacleWExtᶜ)
    (hOpen : ∀ l, Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) :
    range C.disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k := fun x hx =>
  Or.inr ⟨⟨hExt hx, fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨⟨l, hlk⟩, hxl⟩
    exact Set.disjoint_left.mp (ac_cap_range_disjoint_foreign_body hBody C hOpen hlk.symm) hx hxl⟩,
    hBand hx⟩

private lemma ac_locallyFinite_capFamily
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    [SecondCountableTopology M]
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (hNlf : LocallyFinite N)
    (C : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i))
    (hSub : ∀ k i, range (C k i).disc.framing ⊆ N k) :
    LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (C j.1 j.2).disc.framing) := by
  intro x
  obtain ⟨V, hV, hF⟩ := hNlf x
  refine ⟨V, hV, ?_⟩
  have hP : (Sigma.fst : (Σ k, Height2CapIndex (G_W k)) → OG.κ) ⁻¹'
      {k | (N k ∩ V).Nonempty} |>.Finite := by
    apply hF.preimage'
    intro k _
    apply ((finite_univ : (univ : Set (Height2CapIndex (G_W k))).Finite).image (Sigma.mk k)).subset
    rintro ⟨l, i⟩ hl; change l = k at hl; subst l; exact ⟨i, trivial, rfl⟩
  exact hP.subset fun ⟨k, i⟩ ⟨y, hy, hyV⟩ => ⟨y, hSub k i hy, hyV⟩

private lemma ac_disjoint_bodyCarrier_of_stages
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) {S : Set M}
    (h1 : Disjoint S G.stage1.toThickened.thickening)
    (h2A : ∀ h : Fin G.stage1.toThickened.genus, Disjoint S (G.stage2A h).toThickened.thickening)
    (h2B : ∀ h : Fin G.stage1.toThickened.genus, Disjoint S (G.stage2B h).toThickened.thickening) :
    Disjoint S G.toEmbeddedCappedGrope4D.bodyCarrier := by
  rw [Set.disjoint_left]
  intro x hx hxb
  rcases hxb with (hs1 | hs2A) | hs2B
  · exact Set.disjoint_left.mp h1 hx hs1
  · rcases mem_iUnion.mp hs2A with ⟨h, hh⟩
    exact Set.disjoint_left.mp (h2A h) hx hh
  · rcases mem_iUnion.mp hs2B with ⟨h, hh⟩
    exact Set.disjoint_left.mp (h2B h) hx hh

end PrivateHelpers

/-! ## Part 1 — Exact Step A Bridge (`AltBdyTwist` → `SwarmSepSingleGropeBalancedCaps`) -/

section StepABridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Exact Minimal Stage-2 Body-Clearance Gap (`AltCrossWithinStage2BodyClearHyp Q k`)**:
Isolates the exact single obligation separating AGY #23 v3's unconditional balanced
local-core-separated family `E` (from `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d`,
which ALREADY satisfies pairwise core disjointness, `discSelfInterSignSum = 0`, `stage1.thickening`
clearance, foreign-body clearance, and all `Q.dual` clearances inside `altBdySingleGropeRoom Q k`)
from `SwarmSepSingleGropeBalancedCaps Q k`: namely pushing `E` off `(G_W k).stage2A h` and
`(G_W k).stage2B h` (on `OpenD2`) while keeping `stage1` clearance, pairwise core disjointness,
self-transversality, finiteness, triple-freeness, and `discSelfInterSignSum = 0` inside
`altBdySingleGropeRoom Q k`. -/
def AltCrossWithinStage2BodyClearHyp (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) : Prop :=
  ∀ (E : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)),
    Pairwise (fun i i' : Height2CapIndex (G_W k) =>
      Disjoint (range (E i).disc.core) (range (E i').disc.core)) →
    (∀ i, range (E i).disc.framing ⊆ altBdySingleGropeRoom Q k) →
    (∀ i, Disjoint (range (E i).disc.framing) (G_W k).stage1.toThickened.thickening) →
    (∀ i (u v : ClosedD2), u ≠ v → (E i).disc.core u = (E i).disc.core v →
      manifoldTransverseSign4D P.orient (discCoreMap4D (E i).disc) (discCoreMap4D (E i).disc) u.1 v.1 ≠ 0) →
    (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E i).disc.core p.1 = (E i).disc.core p.2}.Finite) →
    (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (E i).disc.core x = (E i).disc.core y → (E i).disc.core x ≠ (E i).disc.core z) →
    (∀ i, discSelfInterSignSum P.orient (E i).disc = 0) →
    ∃ E' : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ i, range (E' i).disc.framing ⊆ altBdySingleGropeRoom Q k) ∧
      (∀ i, Disjoint ((E' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).stage1.toThickened.thickening) ∧
      (∀ i h, Disjoint ((E' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((G_W k).stage2A h).toThickened.thickening) ∧
      (∀ i h, Disjoint ((E' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        ((G_W k).stage2B h).toThickened.thickening) ∧
      Pairwise (fun i i' : Height2CapIndex (G_W k) =>
        Disjoint (range (E' i).disc.core) (range (E' i').disc.core)) ∧
      (∀ i (u v : ClosedD2), u ≠ v → (E' i).disc.core u = (E' i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E' i).disc) (discCoreMap4D (E' i).disc) u.1 v.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E' i).disc.core p.1 = (E' i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (E' i).disc.core x = (E' i).disc.core y → (E' i).disc.core x ≠ (E' i).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (E' i).disc = 0)

/-- **Step A Direct Bridge (`altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear`)**:
Combines AGY #23 v3's unconditional `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` with
`AltCrossWithinStage2BodyClearHyp Q k` and `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d`
to produce a literal `Nonempty (SwarmSepSingleGropeBalancedCaps Q k)`. -/
theorem altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hlf : LocallyFinite N₀)
    (k : OG.κ) (Cgen : V3PreparedTransverseCaps Q k) (Ctf : V3PreparedTripleFreeCaps Cgen)
    (hStage2Clear : AltCrossWithinStage2BodyClearHyp Q k) :
    Nonempty (SwarmSepSingleGropeBalancedCaps Q k) := by
  obtain ⟨E, hE_pw, _, hE_open_int, hE_open_ext, hE_s1, hE_for, hE_dual, hE_sign, hE_fin, hE_nt, hE_bal⟩ :=
    exists_v3_singleGrope_balanced_and_localCoreSeparated_4d Q hN₀_disj hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw hlf k Cgen Ctf
  have hE_room : ∀ i, range (E i).disc.framing ⊆ altBdySingleGropeRoom Q k := by
    intro i x hx
    rcases sepCap_range_subset_open_union_boundary (E i) hx with hopen | hbdy
    · refine ⟨⟨hE_open_int i hopen, hE_open_ext i hopen⟩, ?_⟩
      rintro (hD | hF)
      · rcases mem_iUnion.mp hD with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hE_dual i l) hx hl
      · rcases mem_iUnion.mp hF with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (hE_for i l hne.symm) hx hl
    · exact extCoreBody_subset_altBdySingleGropeRoom Q hN₀_disj hN₀_outer hN₀_other
        hGW_sub hGW_int hBody_pw k (height2CapBoundary_subset_extCoreBody (G_W k) i hbdy)
  obtain ⟨E', hE'_room, hE'_s1, hE'_s2A, hE'_s2B, hE'_pw, hE'_sign, hE'_fin, hE'_nt, hE'_bal⟩ :=
    hStage2Clear E hE_pw hE_room hE_s1 hE_sign hE_fin hE_nt hE_bal
  exact exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d Q hBody_pw k
    ⟨E', hE'_room, fun i => ac_disjoint_bodyCarrier_of_stages (G_W k) (hE'_s1 i) (hE'_s2A i) (hE'_s2B i),
      hE'_pw, hE'_sign, hE'_fin, hE'_nt, hE'_bal⟩

end StepABridge

/-! ## Part 2 — Direct Step B Bridges (`AltBdyTwist` + `CrossShell_GlobalSep4D`) -/

section StepBBridge

/-- **Step B Direct Bridge to `P1BHeight2CoreCapSeparationV3_v2` (`altCross_p1b_sep_v2_of_altBdy_and_threePass`)**:
Directly connects AGY #23 v3's `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` (via
`altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear`) into AGY #24 v2's habitable
three-pass mod-4 global separation engine (`swarm_crossShell_p1b_sep_v2_of_singleGrope`) to produce
literal **`Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3_v2`**. -/
theorem altCross_p1b_sep_v2_of_altBdy_and_threePass
    (hStage2Clear : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      ∀ k : OG.κ, AltCrossWithinStage2BodyClearHyp Q k)
    (hThreePass : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      CrossShellThreePassBalancedSepHyp Q) :
    P1BHeight2CoreCapSeparationV3_v2 :=
  swarm_crossShell_p1b_sep_v2_of_singleGrope
    (fun OG N₀ G_W Q hN₀_disj _ hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw hNlf Cgen Ctf _ _ _ _ k =>
      altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear Q hN₀_disj hN₀_outer hN₀_other
        hGW_sub hGW_int hBody_pw hNlf k (Cgen k) (Ctf k) (hStage2Clear OG N₀ G_W Q k))
    hThreePass

/-- **Direct Bridge to Unchanged Frozen `hP1B_v3` via `AltBdyTwist` + Three-Pass `CrossShell`**:
Chains `altCross_p1b_sep_v2_of_altBdy_and_threePass` + `P1BSeparatedGeometricTowerAssemblyV3_v2`
directly into literal frozen **`Poincare4DModern.Core.hP1B_v3`**. -/
theorem altCross_hP1B_v3_of_altBdy_and_threePass
    (hStage2Clear : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      ∀ k : OG.κ, AltCrossWithinStage2BodyClearHyp Q k)
    (hThreePass : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      CrossShellThreePassBalancedSepHyp Q)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2
    (altCross_p1b_sep_v2_of_altBdy_and_threePass hStage2Clear hThreePass) hAssembly

/-- **Direct Bridge to AGY #24 v2's Infinite-Shell Multi-Crossing Elimination Engine**:
Connects AGY #23 v3's `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` directly into
`swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings` to eliminate arbitrary finite crossing
counts simultaneously across all infinitely many `r`-shells. -/
theorem altCross_v3BalancedCoreCaps_v2_of_altBdy_and_isolatedCrossings
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
    (Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
    (hStage2Clear : ∀ k, AltCrossWithinStage2BodyClearHyp Q k)
    (hIsolated : ∀ B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k,
      ∃ X : CrossShellIsolatedMultiCrossings Q B,
        ∀ d (hd : X.isCross d) (W : Set M),
          IsOpen W →
          ((B (X.target d hd).1).cap (X.target d hd).2).disc.core ''
            {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ W →
          ∀ Z : Set M, IsClosed Z →
            Disjoint Z (range (height2CapBoundary (G_W (X.target d hd).1) (X.target d hd).2).map) →
            CrossShellCleanDualOracle P.orient ((B (X.target d hd).1).cap (X.target d hd).2) W Z) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  let B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k := fun k =>
    Classical.choice (altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear Q hN₀_disj
      hN₀_outer hN₀_other hGW_sub hGW_int hBody_pw hNlf k (Cgen k) (Ctf k) (hStage2Clear k))
  obtain ⟨X, hOracle⟩ := hIsolated B
  exact swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings Q hN₀_disj hN₀_small hGW_sub
    hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B X hOracle

end StepBBridge

/-! ## Part 3 — Repaired Habitable 2-Round Structured Even-Only Seam (`AltCrossStructuredEvenOnlySepHyp`) -/

section StructuredEvenOnlyRepair

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Repaired Habitable 2-Round Structured Even-Only Seam (`AltCrossStructuredEvenOnlySepHyp Q`)**:
Surgical repair of AGY #24's unconditionally refuted `CrossShellEvenOnlyBalancedSepHyp Q`
(`altCross_not_crossShellEvenOnlyBalancedSepHyp`): replaces the arbitrary closed obstacle `Z_fix`
(which admitted the codimension-0 `S¹`-crushing complement `Vᶜ`) with an explicit **finite** set
`O : Set OG.κ` (`Disjoint E O`) of foreign balanced, self-transverse, finite, triple-free,
open-body-clear, dual-clear, within-grope framing-disjoint **smooth 2-disk caps** `F`, requiring
only **core disjointness** `Disjoint (range (C' k hk i).disc.core) (range (F l hl j).disc.core)`.
Since a finite union of immersed 2-disk cores has codimension 2 in 4D, this seam escapes the
`S¹`-crush obstruction while preserving the full 2-round parallel `r`-shell scheduler! -/
def AltCrossStructuredEvenOnlySepHyp (Q : P1BGeometricHandoffV3 OG N₀ G_W) : Prop :=
  ∀ (E O : Set OG.κ) (_hE_fin : E.Finite) (_hO_fin : O.Finite) (_hEO_disj : Disjoint E O)
    (U_amb : Set M) (_hU_open : IsOpen U_amb)
    (_hU_ext : Disjoint U_amb OG.obstacleWExt)
    (_hU_dual : ∀ l, Disjoint U_amb (range (Q.dual l).framing))
    (_hU_foreign : ∀ l, l ∉ E → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hU_coreBody : ∀ k ∈ E, crossShellExtCoreBody (G_W k) ⊆ U_amb)
    (C : ∀ k ∈ E, ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i))
    (δ Λ : ∀ k ∈ E, Height2CapIndex (G_W k) → ℝ)
    (_hColBnd : ∀ k hk i, 0 < δ k hk i ∧ δ k hk i ≤ 1 / 8 ∧ 0 < Λ k hk i ∧ Λ k hk i ≤ 1 / 2)
    (_hColEq : ∀ k hk i (p : StandardHandle), 1 - δ k hk i / 4 ≤ ‖(p.1 : Euc2)‖ →
      (C k hk i).disc.framing p =
        (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
          (extBasisModel4D (crossShellCapSide (G_W k) i) (collarLinMap (Λ k hk i) (handleToEuc4 p))))
    (_hC_within : ∀ k hk, Pairwise (fun i i' : Height2CapIndex (G_W k) =>
      Disjoint (range (C k hk i).disc.framing) (range (C k hk i').disc.framing)))
    (_hC_sub : ∀ k hk i, range (C k hk i).disc.framing ⊆ U_amb)
    (_hC_open_body : ∀ k hk i l,
      Disjoint ((C k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hC_sign : ∀ k hk i (u v : ClosedD2), u ≠ v → (C k hk i).disc.core u = (C k hk i).disc.core v →
      manifoldTransverseSign4D P.orient (discCoreMap4D (C k hk i).disc)
        (discCoreMap4D (C k hk i).disc) u.1 v.1 ≠ 0)
    (_hC_fin : ∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (C k hk i).disc.core p.1 = (C k hk i).disc.core p.2}.Finite)
    (_hC_nt : ∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C k hk i).disc.core x = (C k hk i).disc.core y →
      (C k hk i).disc.core x ≠ (C k hk i).disc.core z)
    (_hC_bal : ∀ k hk i, discSelfInterSignSum P.orient (C k hk i).disc = 0)
    (F : ∀ l ∈ O, ∀ j : Height2CapIndex (G_W l), SmoothCap4D (height2CapBoundary (G_W l) j))
    (_hF_within : ∀ l hl, Pairwise (fun j j' : Height2CapIndex (G_W l) =>
      Disjoint (range (F l hl j).disc.framing) (range (F l hl j').disc.framing)))
    (_hF_open_body : ∀ l hl j m,
      Disjoint ((F l hl j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W m).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hF_dual : ∀ l hl j m, Disjoint (range (F l hl j).disc.framing) (range (Q.dual m).framing))
    (_hF_sign : ∀ l hl j (u v : ClosedD2), u ≠ v → (F l hl j).disc.core u = (F l hl j).disc.core v →
      manifoldTransverseSign4D P.orient (discCoreMap4D (F l hl j).disc)
        (discCoreMap4D (F l hl j).disc) u.1 v.1 ≠ 0)
    (_hF_fin : ∀ l hl j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (F l hl j).disc.core p.1 = (F l hl j).disc.core p.2}.Finite)
    (_hF_nt : ∀ l hl j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (F l hl j).disc.core x = (F l hl j).disc.core y →
      (F l hl j).disc.core x ≠ (F l hl j).disc.core z)
    (_hF_bal : ∀ l hl j, discSelfInterSignSum P.orient (F l hl j).disc = 0),
    ∃ C' : ∀ k ∈ E, ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ k hk i, range (C' k hk i).disc.framing ⊆ U_amb) ∧
      (∀ k hk i l,
        Disjoint ((C' k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ hk₁ i₁ k₂ hk₂ i₂,
        (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
        Disjoint (range (C' k₁ hk₁ i₁).disc.core) (range (C' k₂ hk₂ i₂).disc.core)) ∧
      (∀ k hk i l hl j, Disjoint (range (C' k hk i).disc.core) (range (F l hl j).disc.core)) ∧
      (∀ k hk i (u v : ClosedD2), u ≠ v → (C' k hk i).disc.core u = (C' k hk i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (C' k hk i).disc)
          (discCoreMap4D (C' k hk i).disc) u.1 v.1 ≠ 0) ∧
      (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (C' k hk i).disc.core p.1 = (C' k hk i).disc.core p.2}.Finite) ∧
      (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (C' k hk i).disc.core x = (C' k hk i).disc.core y →
        (C' k hk i).disc.core x ≠ (C' k hk i).disc.core z) ∧
      (∀ k hk i, discSelfInterSignSum P.orient (C' k hk i).disc = 0)

/-- **Two-Round Parallel Global Assembly via Repaired Structured Seam
(`altCross_v3BalancedCoreCaps_v2_of_structuredEvenOnly`)**:
Turns ANY `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` plus the habitable 2-round structured seam
`AltCrossStructuredEvenOnlySepHyp Q` into a literal
**`Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`**:
- Round 0 separates each even shell `2q` inside `U_even q` against ONLY the finite adjacent odd
  cap family `O_adj q = sepEvenRoundLabels OG q \ E_even q` (all distant odd shells are
  automatically separated from `r ⁻¹' sepEvenBand δ_out q` via `sepEvenRoundLabels_disjoint_of_notMem`);
- Cross-parity normal thinning (`sepV3_thinEvenOdd_of_coreClear`) clears even vs. odd full frames;
- Round 1 separates each odd shell `2q + 1` in parallel inside pairwise-disjoint `V_odd q` with `O = ∅`! -/
theorem altCross_v3BalancedCoreCaps_v2_of_structuredEvenOnly
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hStruct : AltCrossStructuredEvenOnlySepHyp Q) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hStd_all := fun k => (B k).exists_standardizedExtCollars
    hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int hBody_pw hNlf
  choose B_std δ_std Λ_std hB_pw hColBnd hColEq using hStd_all
  have hN₀_band : ∀ k, N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := fun k =>
    small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
  obtain ⟨_, _, _, _, _, hNsep_lf, _⟩ :=
    sepEnlargedNhd_axioms hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other hInner_GW hNlf
  let AllDuals : Set M := ⋃ l : OG.κ, range (Q.dual l).framing
  have hAllDuals_closed : IsClosed AllDuals :=
    (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let ForeignBodies (S : Set OG.κ) : Set M :=
    ⋃ l : {l : OG.κ // l ∉ S}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier
  have hForeign_closed (S : Set OG.κ) : IsClosed (ForeignBodies S) :=
    ((hNlf.subset fun l =>
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  -- Round 0: Even shells `2 * q` separated in parallel against FINITE `O_adj q`!
  let E_even (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q}
  let O_adj (q : ℕ) : Set OG.κ := sepEvenRoundLabels OG q \ E_even q
  let U_even (q : ℕ) : Set M :=
    (r ⁻¹' sepEvenBand δ_out q ∩ OG.obstacleWExtᶜ) \ (ForeignBodies (E_even q) ∪ AllDuals)
  have hUeven_open (q : ℕ) : IsOpen (U_even q) :=
    (((isOpen_sepEvenBand δ_out q).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff ((hForeign_closed (E_even q)).union hAllDuals_closed)
  have hRound0_ex : ∀ q : ℕ,
      ∃ C_E : ∀ k ∈ E_even q, ∀ i : Height2CapIndex (G_W k),
        SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k hk i, range (C_E k hk i).disc.framing ⊆ U_even q) ∧
        (∀ k hk i l,
          Disjoint ((C_E k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂,
          (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C_E k₁ hk₁ i₁).disc.core) (range (C_E k₂ hk₂ i₂).disc.core)) ∧
        (∀ k hk i l (_hl : l ∈ O_adj q) j,
          Disjoint (range (C_E k hk i).disc.core) (range ((B_std l).cap j).disc.core)) ∧
        (∀ k hk i (u v : ClosedD2), u ≠ v → (C_E k hk i).disc.core u = (C_E k hk i).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_E k hk i).disc)
            (discCoreMap4D (C_E k hk i).disc) u.1 v.1 ≠ 0) ∧
        (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (C_E k hk i).disc.core p.1 = (C_E k hk i).disc.core p.2}.Finite) ∧
        (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (C_E k hk i).disc.core x = (C_E k hk i).disc.core y →
          (C_E k hk i).disc.core x ≠ (C_E k hk i).disc.core z) ∧
        (∀ k hk i, discSelfInterSignSum P.orient (C_E k hk i).disc = 0) := fun q =>
    hStruct (E_even q) (O_adj q)
      (sepGropeShell_fiber_finite hGW_sub hNlf (2 * q))
      ((sepEvenRoundLabels_finite hGW_sub hNlf q).sdiff)
      (Set.disjoint_left.mpr fun _ hx h => h.2 hx)
      (U_even q) (hUeven_open q)
      (Set.disjoint_left.mpr fun _ hx hobs => hx.1.2 hobs)
      (fun l => Set.disjoint_left.mpr fun _ hx hd => hx.2 (Or.inr (mem_iUnion.mpr ⟨l, hd⟩)))
      (fun l hl => Set.disjoint_left.mpr fun _ hx hb => hx.2 (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩)))
      (fun k hk x hx => by
        have hkb : x ∈ r ⁻¹' sepEvenBand δ_out q := by
          have hb := hN₀_band k (hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
            (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hx)))
          change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
          rwa [show sepGropeShell OG k = 2 * q from hk, ac_sepShellBand_even_eq] at hb
        refine ⟨⟨hkb, Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
          hN₀_disj hN₀_outer hN₀_other hGW_sub k) hx⟩, ?_⟩
        rintro (hF | hD)
        · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
          exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw
            (fun h => hl (by subst h; exact hk))) hx hxl
        · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
          exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_dual Q k l) hx hxl)
      (fun k _ i => (B_std k).cap i)
      (fun k _ i => δ_std k i) (fun k _ i => Λ_std k i)
      (fun k _ i => hColBnd k i) (fun k _ i => hColEq k i)
      (fun k _ => hB_pw k)
      (fun k hk i x hx => by
        have hkb : x ∈ r ⁻¹' sepEvenBand δ_out q := by
          have hb := hN₀_band k ((B_std k).cap_sub i hx)
          change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
          rwa [show sepGropeShell OG k = 2 * q from hk, ac_sepShellBand_even_eq] at hb
        refine ⟨⟨hkb, (B_std k).range_subset_obstacleWExt_compl
          hN₀_disj hN₀_outer hN₀_other hGW_sub i hx⟩, ?_⟩
        rintro (hF | hD)
        · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
          exact Set.disjoint_left.mp ((B_std k).cap_foreign_body i l (fun h => hl (by subst h; exact hk))) hx hxl
        · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
          exact Set.disjoint_left.mp ((B_std k).cap_dual i l) hx hxl)
      (fun k _ i l => (B_std k).cap_open_body i l)
      (fun k _ i => (B_std k).cap_sign i)
      (fun k _ i => (B_std k).cap_finite i)
      (fun k _ i => (B_std k).cap_no_triple i)
      (fun k _ i => (B_std k).cap_balance i)
      (fun l _ j => (B_std l).cap j)
      (fun l _ => hB_pw l)
      (fun l _ j m => (B_std l).cap_open_body j m)
      (fun l _ j m => (B_std l).cap_dual j m)
      (fun l _ j => (B_std l).cap_sign j)
      (fun l _ j => (B_std l).cap_finite j)
      (fun l _ j => (B_std l).cap_no_triple j)
      (fun l _ j => (B_std l).cap_balance j)
  choose C_E hE_sub hE_open hE_pair hE_O hE_sign hE_fin hE_nt hE_bal using hRound0_ex
  -- Mixed family `C_mid` (Round-0 even outputs + untouched standardized odd caps)
  let C_mid : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 2 = 0 then
        C_E (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega) i
      else (B_std k).cap i
  have hCmid_open : ∀ k i l, Disjoint ((C_mid k i).disc.framing ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    intro k i l; dsimp only [C_mid]; split_ifs with h0
    · exact hE_open _ _ _ _ _
    · exact (B_std k).cap_open_body i l
  have hCmid_band : ∀ k i, range (C_mid k i).disc.framing ⊆
      r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := by
    intro k i; dsimp only [C_mid]; split_ifs with h0
    · intro x hx
      have hxU := hE_sub (sepGropeShell OG k / 2) k
        (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega) i hx
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega, ac_sepShellBand_even_eq]
      exact hxU.1.1
    · exact ((B_std k).cap_sub i).trans (hN₀_band k)
  have hCmid_ext : ∀ k i, range (C_mid k i).disc.framing ⊆ OG.obstacleWExtᶜ := by
    intro k i; dsimp only [C_mid]; split_ifs with h0
    · exact (hE_sub _ _ _ _).trans (sdiff_subset.trans inter_subset_right)
    · exact (B_std k).range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub i
  have hCmid_dual : ∀ k i l, Disjoint (range (C_mid k i).disc.framing) (range (Q.dual l).framing) := by
    intro k i l; dsimp only [C_mid]; split_ifs with h0
    · exact Set.disjoint_left.mpr fun _ hx hd =>
        (hE_sub _ _ _ _ hx).2 (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))
    · exact (B_std k).cap_dual i l
  have hCmid_enlarged : ∀ k i, range (C_mid k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k :=
    fun k i => ac_cap_range_subset_enlargedNhd hBody_pw (C_mid k i)
      (hCmid_band k i) (hCmid_ext k i) (hCmid_open k i)
  have hCmid_EO_core : ∀ k l, sepGropeShell OG k % 2 = 0 → sepGropeShell OG l % 2 = 1 → ∀ i j,
      Disjoint (range (C_mid k i).disc.core) (range (C_mid l j).disc.core) := by
    intro k l hk hl i j
    dsimp only [C_mid]
    rw [dite_eq_left hk, dite_eq_right (by omega : sepGropeShell OG l % 2 ≠ 0)]
    set q := sepGropeShell OG k / 2
    have hkq : sepGropeShell OG k = 2 * q := by omega
    by_cases hlR : l ∈ sepEvenRoundLabels OG q
    · have hlO : l ∈ O_adj q := ⟨hlR, fun hmem => by
        change sepGropeShell OG l = 2 * q at hmem; omega⟩
      exact hE_O q k hkq i l hlO j
    · exact ((sepEvenRoundLabels_disjoint_of_notMem q l hlR).preimage r).mono
        (((C_E q k hkq i).disc.range_core_subset.trans (hE_sub q k hkq i)).trans
          (sdiff_subset.trans inter_subset_left))
        (((B_std l).cap j).disc.range_core_subset.trans (((B_std l).cap_sub j).trans (hN₀_band l)))
  -- Cross-parity normal thinning (`sepV3_thinEvenOdd_of_coreClear`)!
  obtain ⟨C_th, hTh_EO, _hTh_lf, hTh_sub, hTh_open, hTh_coreMap, hTh_core, hTh_col⟩ :=
    sepV3_thinEvenOdd_of_coreClear hBody_pw C_mid
      (ac_locallyFinite_capFamily hNsep_lf C_mid hCmid_enlarged) hCmid_open hCmid_EO_core
  let Z₀ : Set M := ⋃ k : {k // sepGropeShell OG k % 2 = 0},
    ⋃ i : Height2CapIndex (G_W k.1), range (C_th k.1 i).disc.framing
  have hZ₀_closed : IsClosed Z₀ :=
    sepEvenOutput_isClosed (sepEnlargedNhd OG N₀ G_W) hNsep_lf (fun k i => C_th k.1 i)
      (fun k i => (hTh_sub k.1 i).trans (hCmid_enlarged k.1 i))
  -- Pairwise-disjoint full-clear odd open rooms `V_odd q`!
  let E_odd (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q + 1}
  let A_item (k : OG.κ) : Set M :=
    crossShellExtCoreBody (G_W k) ∪ ⋃ i : Height2CapIndex (G_W k), range (C_th k i).disc.framing
  have hAitem_cpt (k : OG.κ) : IsCompact (A_item k) :=
    (isCompact_crossShellExtCoreBody (G_W k)).union
      (isCompact_iUnion fun i => isCompact_range (C_th k i).disc.framing.continuous)
  have hAitem_sub_N0 (k : OG.κ) (hk : sepGropeShell OG k % 2 = 1) : A_item k ⊆ N₀ k := by
    refine union_subset
      ((crossShellExtCoreBody_subset_bodyCarrier (G_W k)).trans
        ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub k)))
      (iUnion_subset fun i => (hTh_sub k i).trans ?_)
    dsimp only [C_mid]; rw [dite_eq_right (by omega : sepGropeShell OG k % 2 ≠ 0)]
    exact (B_std k).cap_sub i
  have hAitem_lf : LocallyFinite A_item :=
    hNsep_lf.subset fun k => union_subset
      (subset_union_left.trans' ((crossShellExtCoreBody_subset_bodyCarrier (G_W k)).trans
        ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub k))))
      (iUnion_subset fun i => (hTh_sub k i).trans (hCmid_enlarged k i))
  let A_odd (q : ℕ) : Set M := sepOddCarrier OG A_item q
  obtain ⟨hAodd_cpt, hAodd_lf⟩ := sepOddCarrier_compact_lf hGW_sub hNlf A_item hAitem_cpt hAitem_lf
  have hAodd_pw : Pairwise (fun q q' => Disjoint (A_odd q) (A_odd q')) := by
    intro q q' hqq'
    rw [Set.disjoint_left]; intro x hx1 hx2
    rcases mem_iUnion.mp hx1 with ⟨⟨k, hk⟩, hxk⟩
    rcases mem_iUnion.mp hx2 with ⟨⟨l, hl⟩, hxl⟩
    change sepGropeShell OG k = 2 * q + 1 at hk
    change sepGropeShell OG l = 2 * q' + 1 at hl
    exact Set.disjoint_left.mp (sepV3_originalOddNhd_disjoint hN₀_small hGW_sub
      (by omega) (by omega) (by omega))
      (hAitem_sub_N0 k (by omega) hxk) (hAitem_sub_N0 l (by omega) hxl)
  let U_odd (q : ℕ) : Set M :=
    (r ⁻¹' sepOddBand δ_out q ∩ OG.obstacleWExtᶜ) \ ((ForeignBodies (E_odd q) ∪ AllDuals) ∪ Z₀)
  have hUodd_open (q : ℕ) : IsOpen (U_odd q) :=
    (((isOpen_sepOddBand δ_out q).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff
        (((hForeign_closed (E_odd q)).union hAllDuals_closed).union hZ₀_closed)
  have hAodd_sub_Uodd (q : ℕ) : A_odd q ⊆ U_odd q := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨⟨k, hk⟩, hxk⟩
    have hko : sepGropeShell OG k % 2 = 1 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
    have hband : x ∈ r ⁻¹' sepOddBand δ_out q := by
      have hb := hN₀_band k (hAitem_sub_N0 k hko hxk)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
      rwa [show sepGropeShell OG k = 2 * q + 1 from hk, ac_sepShellBand_odd_eq] at hb
    rcases hxk with hxB | hxC
    · refine ⟨⟨hband, Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
        hN₀_disj hN₀_outer hN₀_other hGW_sub k) hxB⟩, ?_⟩
      rintro ((hF | hD) | hZ)
      · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
        exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw
          (fun h => hl (by subst h; exact hk))) hxB hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_dual Q k l) hxB hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hle⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨i, hxi⟩
        have hlk : l ≠ k := fun h => by rw [h] at hle; omega
        exact Set.disjoint_left.mp (ac_cap_range_disjoint_foreign_body hBody_pw (C_th l i)
          (fun m => (hCmid_open l i m).mono_left (hTh_open l i)) hlk)
          hxi (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hxB)
    · rcases mem_iUnion.mp hxC with ⟨i, hxi⟩
      refine ⟨⟨hband, hCmid_ext k i (hTh_sub k i hxi)⟩, ?_⟩
      rintro ((hF | hD) | hZ)
      · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
        exact Set.disjoint_left.mp (ac_cap_range_disjoint_foreign_body hBody_pw (C_th k i)
          (fun m => (hCmid_open k i m).mono_left (hTh_open k i))
            (fun h => hl (by subst h; exact hk))) hxi hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (hCmid_dual k i l) (hTh_sub k i hxi) hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hle⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨j, hxj⟩
        exact Set.disjoint_left.mp (hTh_EO l k hle hko j i) hxj hxi
  obtain ⟨V_odd, hVodd_open, hA_V, hV_U, hV_pw⟩ :=
    sepLocallyFinite_disjointOpen A_odd U_odd hAodd_cpt hAodd_lf hAodd_pw hUodd_open hAodd_sub_Uodd
  -- Round 1: All odd shells `2 * q + 1` separated in parallel inside `V_odd q` with `O = ∅`!
  choose rc_th hrc_lt hrc_eq using hTh_col
  have hRound1_ex : ∀ q : ℕ,
      ∃ C_O : ∀ k ∈ E_odd q, ∀ i : Height2CapIndex (G_W k),
        SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k hk i, range (C_O k hk i).disc.framing ⊆ V_odd q) ∧
        (∀ k hk i l,
          Disjoint ((C_O k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂,
          (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C_O k₁ hk₁ i₁).disc.core) (range (C_O k₂ hk₂ i₂).disc.core)) ∧
        (∀ k hk i (u v : ClosedD2), u ≠ v → (C_O k hk i).disc.core u = (C_O k hk i).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_O k hk i).disc)
            (discCoreMap4D (C_O k hk i).disc) u.1 v.1 ≠ 0) ∧
        (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (C_O k hk i).disc.core p.1 = (C_O k hk i).disc.core p.2}.Finite) ∧
        (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (C_O k hk i).disc.core x = (C_O k hk i).disc.core y →
          (C_O k hk i).disc.core x ≠ (C_O k hk i).disc.core z) ∧
        (∀ k hk i, discSelfInterSignSum P.orient (C_O k hk i).disc = 0) := by
    intro q
    obtain ⟨C_O, h1, h2, h3, _, h5, h6, h7, h8⟩ :=
      hStruct (E_odd q) ∅
        (sepGropeShell_fiber_finite hGW_sub hNlf (2 * q + 1)) finite_empty (disjoint_empty _)
        (V_odd q) (hVodd_open q)
        (Set.disjoint_left.mpr fun _ hx hobs => (hV_U q hx).1.2 hobs)
        (fun l => Set.disjoint_left.mpr fun _ hx hd =>
          (hV_U q hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))))
        (fun l hl => Set.disjoint_left.mpr fun _ hx hb =>
          (hV_U q hx).2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩))))
        (fun k hk x hx => hA_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inl hx⟩))
        (fun k _ i => C_th k i)
        (fun k _ i => min (δ_std k i) (4 * (1 - rc_th k i)))
        (fun k _ i => Λ_std k i)
        (fun k _ i =>
          let hS := crossShell_shrink_collar_width (hColBnd k i).1 (hColBnd k i).2.1 (hrc_lt k i)
          ⟨hS.1, hS.2.1, (hColBnd k i).2.2.1, (hColBnd k i).2.2.2⟩)
        (fun k hk i p hp => by
          have hS := (crossShell_shrink_collar_width (hColBnd k i).1 (hColBnd k i).2.1 (hrc_lt k i)).2.2
            ‖(p.1 : Euc2)‖ hp
          rw [hrc_eq k i p hS.2]
          dsimp only [C_mid]
          have hne0 : sepGropeShell OG k % 2 ≠ 0 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          rw [dite_eq_right hne0]
          exact hColEq k i p hS.1)
        (fun k hk i i' hne => by
          have hne0 : sepGropeShell OG k % 2 ≠ 0 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          have hsub1 : range (C_th k i).disc.framing ⊆ range ((B_std k).cap i).disc.framing := by
            refine (hTh_sub k i).trans ?_; dsimp only [C_mid]; rw [dite_eq_right hne0]
          have hsub2 : range (C_th k i').disc.framing ⊆ range ((B_std k).cap i').disc.framing := by
            refine (hTh_sub k i').trans ?_; dsimp only [C_mid]; rw [dite_eq_right hne0]
          exact (hB_pw k hne).mono hsub1 hsub2)
        (fun k hk i x hx => hA_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inr (mem_iUnion.mpr ⟨i, hx⟩)⟩))
        (fun k _ i l => (hCmid_open k i l).mono_left (hTh_open k i))
        (fun k hk i u v huv hEq => by
          have hne0 : sepGropeShell OG k % 2 ≠ 0 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          rw [hTh_coreMap k i]; rw [hTh_core k i u, hTh_core k i v] at hEq
          dsimp only [C_mid] at hEq ⊢; rw [dite_eq_right hne0] at hEq ⊢
          exact (B_std k).cap_sign i u v huv hEq)
        (fun k hk i => by
          have hne0 : sepGropeShell OG k % 2 ≠ 0 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          refine ((B_std k).cap_finite i).subset fun ⟨u, v⟩ ⟨huv, hEq⟩ => ⟨huv, ?_⟩
          rw [hTh_core k i u, hTh_core k i v] at hEq
          dsimp only [C_mid] at hEq; rwa [dite_eq_right hne0] at hEq)
        (fun k hk i x y z hxy hxz hyz hEq => by
          have hne0 : sepGropeShell OG k % 2 ≠ 0 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          rw [hTh_core k i x, hTh_core k i y] at hEq; rw [hTh_core k i x, hTh_core k i z]
          dsimp only [C_mid] at hEq ⊢; rw [dite_eq_right hne0] at hEq ⊢
          exact (B_std k).cap_no_triple i x y z hxy hxz hyz hEq)
        (fun k hk i => by
          have hne0 : sepGropeShell OG k % 2 ≠ 0 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
          rw [ac_coreMap_balance_eq P.orient (hTh_coreMap k i)]
          dsimp only [C_mid]; rw [dite_eq_right hne0]
          exact (B_std k).cap_balance i)
        (fun _ hl => hl.elim) (fun _ hl => hl.elim) (fun _ hl => hl.elim) (fun _ hl => hl.elim)
        (fun _ hl => hl.elim) (fun _ hl => hl.elim) (fun _ hl => hl.elim) (fun _ hl => hl.elim)
    exact ⟨C_O, h1, h2, h3, h5, h6, h7, h8⟩
  choose C_O hO_sub hO_open hO_pair hO_sign hO_fin hO_nt hO_bal using hRound1_ex
  -- Assemble combined family into `V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)`!
  let C_final : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 2 = 0 then C_th k i
      else C_O (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega) i
  apply sepBalancedCaps_of_local_surgery Q hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other
    hBody_pw hInner_GW hNlf C_final
  · intro k i x hx; dsimp only [C_final] at hx; split_ifs at hx with h0
    · exact hCmid_band k i (hTh_sub k i (image_subset_range _ _ hx))
    · change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega, ac_sepShellBand_odd_eq]
      exact (hV_U _ (hO_sub _ _ _ _ (image_subset_range _ _ hx))).1.1
  · intro k i x hx; dsimp only [C_final] at hx; split_ifs at hx with h0
    · exact hCmid_ext k i (hTh_sub k i (image_subset_range _ _ hx))
    · exact (hV_U _ (hO_sub _ _ _ _ (image_subset_range _ _ hx))).1.2
  · intro k i l; dsimp only [C_final]; split_ifs with h0
    · exact (hCmid_open k i l).mono_left (hTh_open k i)
    · exact hO_open _ _ _ _ _
  · intro k i l; dsimp only [C_final]; split_ifs with h0
    · exact (hCmid_dual k i l).mono_left ((image_subset_range _ _).trans (hTh_sub k i))
    · exact Set.disjoint_left.mpr fun _ hx hd =>
        (hV_U _ (hO_sub _ _ _ _ (image_subset_range _ _ hx))).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hd⟩)))
  · rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne _ _
    dsimp only [C_final]
    by_cases h1 : sepGropeShell OG k₁ % 2 = 0 <;> by_cases h2 : sepGropeShell OG k₂ % 2 = 0
    · rw [dite_eq_left h1, dite_eq_left h2]
      rw [show range (C_th k₁ i₁).disc.core = range (C_mid k₁ i₁).disc.core from
          congrArg range (funext (hTh_core k₁ i₁)),
        show range (C_th k₂ i₂).disc.core = range (C_mid k₂ i₂).disc.core from
          congrArg range (funext (hTh_core k₂ i₂))]
      dsimp only [C_mid]; rw [dite_eq_left h1, dite_eq_left h2]
      by_cases hq : sepGropeShell OG k₁ / 2 = sepGropeShell OG k₂ / 2
      · obtain ⟨q, hq1, hq2⟩ : ∃ q, sepGropeShell OG k₁ = 2 * q ∧ sepGropeShell OG k₂ = 2 * q :=
          ⟨sepGropeShell OG k₁ / 2, by omega, by omega⟩
        have hCE_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
            a = b → C_E a k ha i = C_E b k hb i := by rintro a b k ha hb i rfl; rfl
        rw [hCE_eq (b := q) (hb := hq1) (by omega), hCE_eq (b := q) (hb := hq2) (by omega)]
        exact hE_pair q k₁ hq1 i₁ k₂ hq2 i₂ hne
      · exact ((ac_sepEvenBand_disjoint δ_out hq).preimage r).mono
          (((C_E _ _ _ _).disc.range_core_subset.trans (hE_sub _ _ _ _)).trans
            (sdiff_subset.trans inter_subset_left))
          (((C_E _ _ _ _).disc.range_core_subset.trans (hE_sub _ _ _ _)).trans
            (sdiff_subset.trans inter_subset_left))
    · rw [dite_eq_left h1, dite_eq_right h2]
      exact Set.disjoint_left.mpr fun x hx1 hx2 =>
        (hV_U _ (hO_sub _ _ _ _ ((C_O _ _ _ _).disc.range_core_subset hx2))).2
          (Or.inr (mem_iUnion.mpr ⟨⟨k₁, h1⟩, mem_iUnion.mpr ⟨i₁, (C_th k₁ i₁).disc.range_core_subset hx1⟩⟩))
    · rw [dite_eq_right h1, dite_eq_left h2]
      exact Set.disjoint_left.mpr fun x hx1 hx2 =>
        (hV_U _ (hO_sub _ _ _ _ ((C_O _ _ _ _).disc.range_core_subset hx1))).2
          (Or.inr (mem_iUnion.mpr ⟨⟨k₂, h2⟩, mem_iUnion.mpr ⟨i₂, (C_th k₂ i₂).disc.range_core_subset hx2⟩⟩))
    · rw [dite_eq_right h1, dite_eq_right h2]
      by_cases hq : sepGropeShell OG k₁ / 2 = sepGropeShell OG k₂ / 2
      · obtain ⟨q, hq1, hq2⟩ : ∃ q, sepGropeShell OG k₁ = 2 * q + 1 ∧ sepGropeShell OG k₂ = 2 * q + 1 :=
          ⟨sepGropeShell OG k₁ / 2, by omega, by omega⟩
        have hCO_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
            a = b → C_O a k ha i = C_O b k hb i := by rintro a b k ha hb i rfl; rfl
        rw [hCO_eq (b := q) (hb := hq1) (by omega), hCO_eq (b := q) (hb := hq2) (by omega)]
        exact hO_pair q k₁ hq1 i₁ k₂ hq2 i₂ hne
      · exact (hV_pw hq).mono
          ((C_O _ _ _ _).disc.range_core_subset.trans (hO_sub _ _ _ _))
          ((C_O _ _ _ _).disc.range_core_subset.trans (hO_sub _ _ _ _))
  · intro k i u v huv hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hTh_coreMap k i]; rw [hTh_core k i u, hTh_core k i v] at hEq
      dsimp only [C_mid] at hEq ⊢; rw [dite_eq_left h0] at hEq ⊢
      exact hE_sign _ _ _ _ u v huv hEq
    · exact hO_sign _ _ _ _ u v huv hEq
  · intro k i; dsimp only [C_final]; split_ifs with h0
    · refine (hE_fin (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega) i).subset
        fun ⟨u, v⟩ ⟨huv, hEq⟩ => ⟨huv, ?_⟩
      rw [hTh_core k i u, hTh_core k i v] at hEq
      dsimp only [C_mid] at hEq; rwa [dite_eq_left h0] at hEq
    · exact hO_fin _ _ _ _
  · intro k i x y z hxy hxz hyz hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hTh_core k i x, hTh_core k i y] at hEq; rw [hTh_core k i x, hTh_core k i z]
      dsimp only [C_mid] at hEq ⊢; rw [dite_eq_left h0] at hEq ⊢
      exact hE_nt _ _ _ _ x y z hxy hxz hyz hEq
    · exact hO_nt _ _ _ _ x y z hxy hxz hyz hEq
  · intro k i; dsimp only [C_final]; split_ifs with h0
    · rw [ac_coreMap_balance_eq P.orient (hTh_coreMap k i)]
      dsimp only [C_mid]; rw [dite_eq_left h0]
      exact hE_bal _ _ _ _
    · exact hO_bal _ _ _ _

end StructuredEvenOnlyRepair

section StructuredExports

/-- **Top-Level Bridge via Repaired Structured 2-Round Seam (`altCross_p1b_sep_v2_of_altBdy_and_structuredEvenOnly`)**:
Chains AGY #23 v3's `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` +
`AltCrossWithinStage2BodyClearHyp` + the habitable 2-round `AltCrossStructuredEvenOnlySepHyp`
into literal **`Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3_v2`**. -/
theorem altCross_p1b_sep_v2_of_altBdy_and_structuredEvenOnly
    (hStage2Clear : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      ∀ k : OG.κ, AltCrossWithinStage2BodyClearHyp Q k)
    (hStruct : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      AltCrossStructuredEvenOnlySepHyp Q) :
    P1BHeight2CoreCapSeparationV3_v2 := by
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw _hCapBody hInner_GW Q hNlf Cgen Ctf _Ncopy _hNcopy_sub
    _hNcopy_foreign _hFactory
  let B k := Classical.choice (altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear Q
    hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int hBody_pw hNlf k (Cgen k) (Ctf k)
    (hStage2Clear OG N₀ G_W Q k))
  exact ⟨sepEnlargedNhd OG N₀ G_W,
    altCross_v3BalancedCoreCaps_v2_of_structuredEvenOnly Q hN₀_disj hN₀_small hGW_sub hGW_int
      hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B (hStruct OG N₀ G_W Q)⟩

/-- Direct corollary into literal frozen `Poincare4DModern.Core.hP1B_v3`. -/
theorem altCross_hP1B_v3_of_altBdy_and_structuredEvenOnly
    (hStage2Clear : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      ∀ k : OG.κ, AltCrossWithinStage2BodyClearHyp Q k)
    (hStruct : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      AltCrossStructuredEvenOnlySepHyp Q)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2
    (altCross_p1b_sep_v2_of_altBdy_and_structuredEvenOnly hStage2Clear hStruct) hAssembly

end StructuredExports

/-! ## Part 4 — Direct Frozen `hP1B_v3` Bypass Routes (Mission #2) -/

section DirectFrozenBypass

/-- **Direct Bypass of Over-Constrained `V3BalancedCoreCaps_v2` (`altCross_hP1B_v3_of_preparedTower_direct`)**:
Proves literal frozen **`Poincare4DModern.Core.hP1B_v3`** directly from
`P1BPreparedGeometricTowerAssemblyV3` via `hP1B_v3_of_preparedGeometricTowerAssembly`, completely
bypassing `V3BalancedCoreCaps_v2.cap_dual` (avoiding immersed/crossing dual collisions proved in
`Obstructions4D`) and fixed unmodified Stage-2 bodies! -/
theorem altCross_hP1B_v3_of_preparedTower_direct
    (hPrep : P1BPreparedGeometricTowerAssemblyV3) : hP1B_v3 :=
  hP1B_v3_of_preparedGeometricTowerAssembly hPrep

/-- **Thin-Body AltBdyTwist + CrossShell Bypass to Frozen `hP1B_v3` (`altCross_hP1B_v3_of_thinBody_altCross`)**:
Chains `ThinBodyHandoff4D.hP1B_v3_of_thinBody_v2` with AGY #23 v3's unconditional
`exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` + AGY #24 v2's three-pass engine directly
on the radially thinned handoff `(G_W_thin, Q_thin)` (where original caps and Stage-1 linking annuli
already lie strictly inside `sepSurgeryOpen Q_thin k`), proving literal frozen **`Poincare4DModern.Core.hP1B_v3`**. -/
theorem altCross_hP1B_v3_of_thinBody_altCross
    (hThinStage2Clear :
      ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
        (OG : TwoScaleProp16_1Output P δ_out η_fill)
        (N₀ : OG.κ → Set M)
        (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
        (Q : P1BGeometricHandoffV3 OG N₀ G_W)
        (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
        (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
        (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin)
        (_hOrigCap_open : ∀ k (i : Height2CapIndex (G_W k)),
          range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k)
        (_hShell_open : ∀ k (j : Fin (G_W k).stage1.toThickened.genus),
          (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k),
        ∀ k : OG.κ, AltCrossWithinStage2BodyClearHyp Q_thin k)
    (hThinThreePass :
      ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
        (OG : TwoScaleProp16_1Output P δ_out η_fill)
        (N₀ : OG.κ → Set M)
        (G_W_thin : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
        (Q_thin : P1BGeometricHandoffV3 OG N₀ G_W_thin),
        CrossShellThreePassBalancedSepHyp Q_thin)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 := by
  refine hP1B_v3_of_thinBody_v2 ?_ hAssembly
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀ hN₀_disj hN₀_small G_W _hGW_sub _hGW_int
    hN₀_outer hN₀_other _hBody_pw _hCapBody Q hNlf Cgen G_W_thin Q_thin hThin_sub hThin_int
    hThin_body_pw hThin_capBody hThin_inner hOrigCap_open hShell_open
  let Cgen_thin k := Classical.choice (Q_thin.exists_preparedTransverseCaps
    hN₀_disj hN₀_outer hN₀_other hThin_sub hThin_int hThin_capBody hNlf k)
  let Ctf_thin k := Classical.choice (Cgen_thin k).exists_preparedTripleFreeCaps
  let B_thin k := Classical.choice (altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear
    Q_thin hN₀_disj hN₀_outer hN₀_other hThin_sub hThin_int hThin_body_pw hNlf k
    (Cgen_thin k) (Ctf_thin k)
    (hThinStage2Clear OG N₀ G_W Q Cgen G_W_thin Q_thin hOrigCap_open hShell_open k))
  exact ⟨sepEnlargedNhd OG N₀ G_W_thin,
    swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope Q_thin hN₀_disj hN₀_small hThin_sub
      hN₀_outer hN₀_other hThin_body_pw hThin_inner hNlf B_thin
      (hThinThreePass OG N₀ G_W_thin Q_thin)⟩

/-- **Frontier #4 Diagnostic Certificate (`altCross_frontier4_diagnostic_summary`)**:
Packages simultaneously:
1. The unconditional refutation of both arbitrary-`Z_fix` 2-round CrossShell seams
   (`¬ CrossShellEvenOnlyCoreSepHyp Q ∧ ¬ CrossShellEvenOnlyBalancedSepHyp Q`) whenever any grope
   admits `SwarmSepSingleGropeBalancedCaps Q k`, and
2. The direct frozen `hP1B_v3` bypass route via `P1BPreparedGeometricTowerAssemblyV3`. -/
theorem altCross_frontier4_diagnostic_summary
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hlf : LocallyFinite N₀)
    (k : OG.κ) (B : SwarmSepSingleGropeBalancedCaps Q k) :
    (¬ CrossShellEvenOnlyCoreSepHyp Q ∧ ¬ CrossShellEvenOnlyBalancedSepHyp Q) ∧
    (P1BPreparedGeometricTowerAssemblyV3 → hP1B_v3) :=
  ⟨⟨altCross_not_crossShellEvenOnlyCoreSepHyp Q hN₀_disj hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw hlf k B,
    altCross_not_crossShellEvenOnlyBalancedSepHyp Q hN₀_disj hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw hlf k B⟩,
   altCross_hP1B_v3_of_preparedTower_direct⟩

end DirectFrozenBypass

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.altCross_singleGropeBalancedCaps_of_altBdyTwist_and_stage2Clear
#print axioms Poincare4DModern.Core.altCross_p1b_sep_v2_of_altBdy_and_threePass
#print axioms Poincare4DModern.Core.altCross_hP1B_v3_of_altBdy_and_threePass
#print axioms Poincare4DModern.Core.altCross_v3BalancedCoreCaps_v2_of_altBdy_and_isolatedCrossings
#print axioms Poincare4DModern.Core.altCross_v3BalancedCoreCaps_v2_of_structuredEvenOnly
#print axioms Poincare4DModern.Core.altCross_p1b_sep_v2_of_altBdy_and_structuredEvenOnly
#print axioms Poincare4DModern.Core.altCross_hP1B_v3_of_altBdy_and_structuredEvenOnly
#print axioms Poincare4DModern.Core.altCross_hP1B_v3_of_preparedTower_direct
#print axioms Poincare4DModern.Core.altCross_hP1B_v3_of_thinBody_altCross
#print axioms Poincare4DModern.Core.altCross_frontier4_diagnostic_summary
