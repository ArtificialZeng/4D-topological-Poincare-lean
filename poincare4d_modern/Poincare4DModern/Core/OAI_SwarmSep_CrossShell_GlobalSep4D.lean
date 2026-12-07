import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_IterElim4D
import Poincare4DModern.Core.OAI_SwarmSep_PartitionThin4D
import Poincare4DModern.Core.OAI_SwarmSep_ProperThin4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_GlobalSep4D

/-!
# Cross-Shell Separation Engine (Part 4) — Global `r`-Shell Chromatic Separation & `V3BalancedCoreCaps_v2` Assembly

Complete global cross-index (`k ≠ k'`) `r`-shell separation engine turning single-grope
balanced cap families `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` into literal
`Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))` (and full-frame-separated
variants via `.exists_separatedFrames`), using the hot compiled `.olean`s:
- `OAI_SwarmSep_PartitionThin4D` (`sepFamily_thinAcrossPartition`, `sepV3_thinEvenOdd_of_coreClear`)
- `OAI_SwarmSep_ProperThin4D` (`SmoothCap4D.sep_thinProperIntoOpen`)
- `OAI_SwarmSep_ProperAssembly4D` (`sepSurgeryOpen`, `sepBalancedCaps_of_coreSurgery`)
- `OAI_SwarmSep_FinitePush4D` (`sepFinite_batchedCorePush`)
- `OAI_SwarmSep_Round04D` & `OAI_SwarmSep_Round14D` (`sepEvenRoundLabels`, `sepV3_originalOddNhd_disjoint`, `sepEvenOutput_isClosed`)
- `OAI_SwarmSep_OddBatch4D` & `OAI_SwarmSep_Assemble4D` (`sepLocallyFinite_disjointOpen`, `sepBalancedCaps_of_local_surgery`)
- `OAI_SwarmSep_CrossShell_SingleGrope4D`, `ExteriorTube4D`, `IterElim4D`
- `OAI_SwarmSep_V2Assembly_GlobalSep4D`

## Main Exported Theorems
1. `swarm_crossShell_thinProper_preserves_balance`:
   Upgrades `SmoothCap4D.sep_thinProperIntoOpen` to preserve `cap_sign`, `cap_finite`,
   `cap_no_triple`, and exact `discSelfInterSignSum` (including `= 0`) plus a fixed outer collar.
2. `swarm_crossShell_openRoom_evenWindow_balancedPush`:
   Executes `swarm_crossShell_finiteCorePush_preserves_balance` on any finite `sepEvenRoundLabels OG q`
   window of jointly triple-free single-grope balanced caps inside an open room `N`, yielding
   pairwise core-disjoint balanced caps via compactly supported relative diffeomorphisms.
3. `CrossShellEvenOnlyCoreSepHyp` → `CrossShellEvenOnlyBalancedSepHyp` →
   `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly`:
   **Two-round truly parallel `r`-shell scheduler** operating directly on
   `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` with **automatic exterior collar
   standardization** (`exists_standardizedExtCollars`) preserved across Round-0 cross-parity
   thinning (`sepV3_thinEvenOdd_of_coreClear`) into Round 1!
4. `CrossShellThreePassBalancedSepHyp` → `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope`:
   **Three-pass mod-4 global `r`-shell scheduler** (Pass 1: shells `4p`; Pass 2: shells `4p + 2`;
   cross-parity `sepV3_thinEvenOdd_of_coreClear` + mod-4 odd `sepFamily_thinAcrossPartition`;
   Pass 3: all odd shells `2q + 1` in parallel inside pairwise-disjoint `V_odd q`) allowing
   neighbor caps `L_minus, L_plus` to be modified strictly inside `U_amb` while preserving
   algebraic balance `discSelfInterSignSum = 0` everywhere!
5. `crossShellThreePass_of_evenOnly`, `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_coreLevel`,
   `swarm_crossShell_p1b_sep_v2_of_singleGrope`, `swarm_crossShell_p1b_sep_v2_of_singleGrope_evenOnly`,
   `swarm_crossShell_p1b_sep_v2_of_singleGrope_coreLevel`, and
   `swarm_crossShell_v3BalancedCoreCaps_v2_separatedFrames`.
6. **Direct Oracle-Driven Multi-Crossing Global Assembly (`swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings`)**:
   Wires Part-3 strong-induction multi-crossing elimination (`swarm_crossShell_eliminate_all_crossings_balanced_ST`)
   simultaneously across ALL infinitely many `r`-shells `q : ℕ` on an infinite locally finite
   family `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` with arbitrary finite counts `N_k` of
   transverse crossings per isolated crossing pair `(d_k, t_k)`, outputting a literal
   `Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Proper Normal Thinning Balance Upgrade & Radial Band Helpers -/

section ProperThinAndBands

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Proper Normal Thinning Balance Preservation (`swarm_crossShell_thinProper_preserves_balance`)**:
Upgrades `SmoothCap4D.sep_thinProperIntoOpen` (`ProperThin4D`) so that any balanced,
self-transverse, finite, triple-free cap whose interior core and proper outer open-base collar
lie in an open set `V` can be thinned into `V` while preserving exact `discCoreMap4D`,
`cap_sign`, `cap_finite`, `cap_no_triple`, `discSelfInterSignSum`, and an exact fixed outer collar. -/
theorem swarm_crossShell_thinProper_preserves_balance
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V)
    (hCore : ∀ u : ClosedD2, (u : Euc2) ∈ OpenD2 → C.disc.core u ∈ V)
    (r_col : ℝ) (hrcol : r_col < 1)
    (hCollar : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → C.disc.framing p ∈ V)
    (hSign : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1 ≠ 0)
    (hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hNT : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z) :
    ∃ D : SmoothCap4D b,
      range D.disc.framing ⊆ range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      (∃ R : ℝ, R < 1 ∧ ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = C.disc.framing p) ∧
      (∀ u v : ClosedD2, u ≠ v → D.disc.core u = D.disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z) ∧
      discSelfInterSignSum orient D.disc = discSelfInterSignSum orient C.disc := by
  obtain ⟨D, hSub, hOpen, hCoreMap, hCoreEq, hCol⟩ :=
    C.sep_thinProperIntoOpen hVo hCore r_col hrcol hCollar
  refine ⟨D, hSub, hOpen, hCoreMap, hCoreEq, hCol, ?_, ?_, ?_, ?_⟩
  · intro u v huv hEq
    rw [hCoreMap]; rw [hCoreEq u, hCoreEq v] at hEq; exact hSign u v huv hEq
  · simpa only [hCoreEq] using hFin
  · intro x y z hxy hxz hyz hEq
    rw [hCoreEq x, hCoreEq y] at hEq; rw [hCoreEq x, hCoreEq z]; exact hNT x y z hxy hxz hyz hEq
  · have he : (fun u : Euc2 => D.disc.extMap (euc2ProdToEuc4 (u, 0))) =
        fun u : Euc2 => C.disc.extMap (euc2ProdToEuc4 (u, 0)) := hCoreMap
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [he]

/-- Utility: shrinking a standardized collar width `δ` to stay within a fixed-collar radius `rc < 1`. -/
lemma crossShell_shrink_collar_width {δ rc : ℝ} (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hrc : rc < 1) :
    let δ' := min δ (4 * (1 - rc))
    0 < δ' ∧ δ' ≤ 1 / 8 ∧
    (∀ t : ℝ, 1 - δ' / 4 ≤ t → 1 - δ / 4 ≤ t ∧ rc ≤ t) := by
  intro δ'
  refine ⟨lt_min hδ0 (by linarith), (min_le_left _ _).trans hδ8, fun t ht => ?_⟩
  have h1 : δ' ≤ δ := min_le_left _ _
  have h2 : δ' ≤ 4 * (1 - rc) := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

private lemma cs_sepEvenBand_disjoint (δ : ControlRadius) {q q' : ℕ} (hqq' : q ≠ q') :
    Disjoint (sepEvenBand δ q) (sepEvenBand δ q') :=
  (sepEvenBand_pairwise_disjoint_closure δ hqq').mono subset_closure subset_closure

private lemma cs_sepShellBand_even_eq (δ : ControlRadius) (q : ℕ) :
    sepShellBand δ (2 * q) = sepEvenBand δ q := by
  have h0 : (2 * q) % 2 = 0 := by omega
  have h1 : (2 * q) / 2 = q := by omega
  simp only [sepShellBand, h0, ↓reduceIte, h1]

private lemma cs_sepShellBand_odd_eq (δ : ControlRadius) (q : ℕ) :
    sepShellBand δ (2 * q + 1) = sepOddBand δ q := by
  have h0 : (2 * q + 1) % 2 ≠ 0 := by omega
  have h1 : (2 * q + 1) / 2 = q := by omega
  simp only [sepShellBand, ite_eq_right h0, h1]

private lemma cs_cap_range_disjoint_foreign_body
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

private lemma cs_cap_range_subset_enlargedNhd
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
    exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody C hOpen hlk.symm) hx hxl⟩,
    hBand hx⟩

private lemma cs_locallyFinite_capFamily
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

private lemma cs_cap_range_subset_obstacleWExt_compl
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    [SecondCountableTopology M]
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    {k : OG.κ} {i : Height2CapIndex (G_W k)}
    (C : SmoothCap4D (height2CapBoundary (G_W k) i))
    (hOpenExt : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) :
    range C.disc.framing ⊆ OG.obstacleWExtᶜ :=
  (sepCap_range_subset_open_union_boundary C).trans (union_subset hOpenExt
    ((height2CapBoundary_subset_crossShellExtCoreBody (G_W k) i).trans
      (disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
        hN₀_disj hN₀_outer hN₀_other hGW_sub k))))

private lemma cs_coreMap_balance_eq
    {K : Set M} {b : FramedDiskBoundary M K}
    (orient : SmoothOrientation4D M) {C₁ C₂ : SmoothCap4D b}
    (hMap : discCoreMap4D C₁.disc = discCoreMap4D C₂.disc) :
    discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₂.disc := by
  have he : (fun u : Euc2 => C₁.disc.extMap (euc2ProdToEuc4 (u, 0))) =
      fun u : Euc2 => C₂.disc.extMap (euc2ProdToEuc4 (u, 0)) := hMap
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [he]

end ProperThinAndBands

/-! ## Part 2 — Unconditional Open-Room Balanced Even-Window Push (`FinitePush4D`) -/

section OpenRoomEvenWindowPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Unconditional Balanced Even-Window Core Push (`swarm_crossShell_openRoom_evenWindow_balancedPush`)**:
For any finite `sepEvenRoundLabels OG q` window of jointly triple-free single-grope balanced caps
whose full frames (including attaching boundaries, e.g. on a thinned-body handoff `Q_thin`) lie
inside an open room `N` avoiding `OG.obstacleW`, executes `exists_finite_coreSeparatedCaps` while
preserving `cap_sign`, `cap_finite`, `cap_no_triple`, AND **`discSelfInterSignSum P.orient = 0`**
on every cap in the window via compactly supported relative diffeomorphisms `Φ j`! -/
theorem swarm_crossShell_openRoom_evenWindow_balancedPush
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (q : ℕ)
    {N : Set M} (hNo : IsOpen N) (hNK : Disjoint N OG.obstacleW)
    (hBN : ∀ k ∈ sepEvenRoundLabels OG q, ∀ i, range ((B k).cap i).disc.framing ⊆ N)
    (hCrossFin : ∀ k₁ ∈ sepEvenRoundLabels OG q, ∀ i₁, ∀ k₂ ∈ sepEvenRoundLabels OG q, ∀ i₂,
      (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
      {u : Euc2 | u ∈ ClosedD2 ∧ ((B k₁).cap i₁).zeroSheetPush u ∈ range ((B k₂).cap i₂).disc.core}.Finite)
    (hNoTriple : ∀ j₁ j₂ j₃ : Σ k : {k // k ∈ sepEvenRoundLabels OG q}, Height2CapIndex (G_W k.1),
      j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      Disjoint (range ((B j₁.1.1).cap j₁.2).disc.core ∩ range ((B j₂.1.1).cap j₂.2).disc.core)
        (range ((B j₃.1.1).cap j₃.2).disc.core))
    (hSingle : ∀ j₁ j₂ : Σ k : {k // k ∈ sepEvenRoundLabels OG q}, Height2CapIndex (G_W k.1),
      j₁ ≠ j₂ → ∀ u ∈ ClosedD2,
      ((B j₁.1.1).cap j₁.2).zeroSheetPush u ∈ range ((B j₂.1.1).cap j₂.2).disc.core →
      ∀ v ∈ ClosedD2, ((B j₁.1.1).cap j₁.2).zeroSheetPush u = ((B j₁.1.1).cap j₁.2).zeroSheetPush v →
        v = u) :
    let J := Σ k : {k // k ∈ sepEvenRoundLabels OG q}, Height2CapIndex (G_W k.1)
    ∃ (E : ∀ j : J, SmoothCap4D (height2CapBoundary (G_W j.1.1) j.2))
      (Φ : J → SmoothDiffeo4D M),
      Pairwise (fun j₁ j₂ : J => Disjoint (range (E j₁).disc.core) (range (E j₂).disc.core)) ∧
      (∀ j : J, range (E j).disc.framing ⊆ N) ∧
      (∀ j : J, ∀ x ∉ N, Φ j x = x) ∧
      (∀ j : J, ∀ p : attachingRegion,
        Φ j ((height2CapBoundary (G_W j.1.1) j.2).map p) = (height2CapBoundary (G_W j.1.1) j.2).map p) ∧
      (∀ j : J, ∀ u v : ClosedD2, u ≠ v → (E j).disc.core u = (E j).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E j).disc) (discCoreMap4D (E j).disc) u.1 v.1 ≠ 0) ∧
      (∀ j : J, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E j).disc.core p.1 = (E j).disc.core p.2}.Finite) ∧
      (∀ j : J, ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        (E j).disc.core x = (E j).disc.core y → (E j).disc.core x ≠ (E j).disc.core z) ∧
      (∀ j : J, discSelfInterSignSum P.orient (E j).disc = 0) := by
  classical
  have hWinFin : (sepEvenRoundLabels OG q).Finite := sepEvenRoundLabels_finite hGW_sub hNlf q
  have : Finite {k // k ∈ sepEvenRoundLabels OG q} := hWinFin.to_subtype
  let J := Σ k : {k // k ∈ sepEvenRoundLabels OG q}, Height2CapIndex (G_W k.1)
  let b (j : J) := height2CapBoundary (G_W j.1.1) j.2
  let C (j : J) : SmoothCap4D (b j) := (B j.1.1).cap j.2
  have hne_lift : ∀ {j₁ j₂ : J}, j₁ ≠ j₂ →
      (⟨j₁.1.1, j₁.2⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨j₂.1.1, j₂.2⟩ := by
    rintro ⟨⟨k₁, hk₁⟩, i₁⟩ ⟨⟨k₂, hk₂⟩, i₂⟩ hne hEq
    apply hne; cases hEq; rfl
  exact swarm_crossShell_finiteCorePush_preserves_balance P.orient b C hNo hNK
    (fun j => hBN j.1.1 j.1.2 j.2)
    (fun j₁ j₂ h => (SwarmSepSingleGropeBalancedCaps.cap_disjoint_other_boundary B hBody_pw
      ⟨j₁.1.1, j₁.2⟩ ⟨j₂.1.1, j₂.2⟩ (hne_lift h)).mono_left (C j₁).disc.range_core_subset)
    (fun j => ((B j.1.1).cap_finite j.2 |>.image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2))).subset
      fun u ⟨hu, v, hv, hvu, hEq⟩ =>
        ⟨(⟨u, hu⟩, ⟨v, hv⟩),
          ⟨fun h => hvu (congrArg Subtype.val h).symm,
            ((C j).zeroSheetPush_eq_core ⟨u, hu⟩).symm.trans
              (hEq.trans ((C j).zeroSheetPush_eq_core ⟨v, hv⟩))⟩, rfl⟩)
    (fun j₁ j₂ h => hCrossFin j₁.1.1 j₁.1.2 j₁.2 j₂.1.1 j₂.1.2 j₂.2 (hne_lift h))
    hSingle hNoTriple
    (fun j => (B j.1.1).cap_sign j.2)
    (fun j => (B j.1.1).cap_finite j.2)
    (fun j => (B j.1.1).cap_no_triple j.2)
    (fun j => (B j.1.1).cap_balance j.2)

end OpenRoomEvenWindowPush

/-! ## Part 3 — Two-Round Truly Parallel Cross-Shell Separation Engine (Even-Only + Standardized Collars) -/

section TwoRoundEvenOnly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Minimal Core-Level Finite-Window Balanced Separation Obligation (`CrossShellEvenOnlyCoreSepHyp Q`)**:
Receives a finite active set `E : Set OG.κ` inside an open room `U_amb` (containing every active
exterior core body `crossShellExtCoreBody (G_W k)` and avoiding `OG.obstacleWExt`, all duals, and
all foreign bodies `l ∉ E`), a closed untouched obstacle `Z_fix` avoiding every active exterior
core body, and **already balanced, finite, triple-free, within-grope full-frame-disjoint,
exterior-collar-standardized** caps `C k i` inside `U_amb`.
Only needs to return updated balanced caps whose **interior cores** and a proper outer open-base
collar lie in `U_amb \ AllBodies` (upgraded automatically to full open-base frames via
`ProperThin4D.sep_thinProperIntoOpen`). -/
def CrossShellEvenOnlyCoreSepHyp (Q : P1BGeometricHandoffV3 OG N₀ G_W) : Prop :=
  ∀ (E : Set OG.κ) (_hE_fin : E.Finite)
    (U_amb : Set M) (_hU_open : IsOpen U_amb)
    (_hU_ext : Disjoint U_amb OG.obstacleWExt)
    (_hU_dual : ∀ l, Disjoint U_amb (range (Q.dual l).framing))
    (_hU_foreign : ∀ l, l ∉ E → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hU_coreBody : ∀ k ∈ E, crossShellExtCoreBody (G_W k) ⊆ U_amb)
    (Z_fix : Set M) (_hZ_closed : IsClosed Z_fix)
    (_hZ_coreBody : ∀ k ∈ E, Disjoint Z_fix (crossShellExtCoreBody (G_W k)))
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
    (_hC_bal : ∀ k hk i, discSelfInterSignSum P.orient (C k hk i).disc = 0),
    ∃ C' : ∀ k ∈ E, ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ k hk i (u : ClosedD2), (u : Euc2) ∈ OpenD2 →
        (C' k hk i).disc.core u ∈ U_amb \ ⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k hk i, ∃ r_col : ℝ, r_col < 1 ∧
        ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
          (C' k hk i).disc.framing p ∈ U_amb \ ⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ hk₁ i₁ k₂ hk₂ i₂,
        (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
        Disjoint (range (C' k₁ hk₁ i₁).disc.core) (range (C' k₂ hk₂ i₂).disc.core)) ∧
      (∀ k hk i, Disjoint (range (C' k hk i).disc.core) Z_fix) ∧
      (∀ k hk i (u v : ClosedD2), u ≠ v → (C' k hk i).disc.core u = (C' k hk i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (C' k hk i).disc)
          (discCoreMap4D (C' k hk i).disc) u.1 v.1 ≠ 0) ∧
      (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (C' k hk i).disc.core p.1 = (C' k hk i).disc.core p.2}.Finite) ∧
      (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (C' k hk i).disc.core x = (C' k hk i).disc.core y →
        (C' k hk i).disc.core x ≠ (C' k hk i).disc.core z) ∧
      (∀ k hk i, discSelfInterSignSum P.orient (C' k hk i).disc = 0)

/-- **Full-Frame Finite-Window Balanced Separation Obligation (`CrossShellEvenOnlyBalancedSepHyp Q`)**:
Same minimal standardized single-grope balanced input as `CrossShellEvenOnlyCoreSepHyp Q`,
returning full-frame `U_amb`-contained, open-body-clear, pairwise core-disjoint balanced caps
avoiding `Z_fix`. -/
def CrossShellEvenOnlyBalancedSepHyp (Q : P1BGeometricHandoffV3 OG N₀ G_W) : Prop :=
  ∀ (E : Set OG.κ) (_hE_fin : E.Finite)
    (U_amb : Set M) (_hU_open : IsOpen U_amb)
    (_hU_ext : Disjoint U_amb OG.obstacleWExt)
    (_hU_dual : ∀ l, Disjoint U_amb (range (Q.dual l).framing))
    (_hU_foreign : ∀ l, l ∉ E → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hU_coreBody : ∀ k ∈ E, crossShellExtCoreBody (G_W k) ⊆ U_amb)
    (Z_fix : Set M) (_hZ_closed : IsClosed Z_fix)
    (_hZ_coreBody : ∀ k ∈ E, Disjoint Z_fix (crossShellExtCoreBody (G_W k)))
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
    (_hC_bal : ∀ k hk i, discSelfInterSignSum P.orient (C k hk i).disc = 0),
    ∃ C' : ∀ k ∈ E, ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ k hk i, range (C' k hk i).disc.framing ⊆ U_amb) ∧
      (∀ k hk i l,
        Disjoint ((C' k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ hk₁ i₁ k₂ hk₂ i₂,
        (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
        Disjoint (range (C' k₁ hk₁ i₁).disc.core) (range (C' k₂ hk₂ i₂).disc.core)) ∧
      (∀ k hk i, Disjoint (range (C' k hk i).disc.core) Z_fix) ∧
      (∀ k hk i (u v : ClosedD2), u ≠ v → (C' k hk i).disc.core u = (C' k hk i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (C' k hk i).disc)
          (discCoreMap4D (C' k hk i).disc) u.1 v.1 ≠ 0) ∧
      (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (C' k hk i).disc.core p.1 = (C' k hk i).disc.core p.2}.Finite) ∧
      (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (C' k hk i).disc.core x = (C' k hk i).disc.core y →
        (C' k hk i).disc.core x ≠ (C' k hk i).disc.core z) ∧
      (∀ k hk i, discSelfInterSignSum P.orient (C' k hk i).disc = 0)

/-- Automatic `ProperThin4D` upgrade: core-level finite-window balanced separation implies
full-frame finite-window balanced separation. -/
theorem crossShellEvenOnly_of_coreLevel
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (hCoreHyp : CrossShellEvenOnlyCoreSepHyp Q) :
    CrossShellEvenOnlyBalancedSepHyp Q := by
  classical
  intro E hE_fin U_amb hU_open hU_ext hU_dual hU_foreign hU_coreBody
    Z_fix hZ_closed hZ_coreBody C δ Λ hColBnd hColEq hC_within hC_sub hC_open_body
    hC_sign hC_fin hC_nt hC_bal
  obtain ⟨C₀, hCore, hCol, hPair, hZ, hSign, hFin, hNT, hBal⟩ :=
    hCoreHyp E hE_fin U_amb hU_open hU_ext hU_dual hU_foreign hU_coreBody
      Z_fix hZ_closed hZ_coreBody C δ Λ hColBnd hColEq hC_within hC_sub hC_open_body
      hC_sign hC_fin hC_nt hC_bal
  let AllBodies : Set M := ⋃ l : OG.κ, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  have hAllBodies_closed : IsClosed AllBodies :=
    (hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
      (hGW_sub l)).isClosed_iUnion fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed
  have hV_open : IsOpen (U_amb \ AllBodies) := hU_open.sdiff hAllBodies_closed
  have hThin_ex : ∀ k (hk : k ∈ E) (i : Height2CapIndex (G_W k)),
      ∃ D : SmoothCap4D (height2CapBoundary (G_W k) i),
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb \ AllBodies ∧
        (∀ u, D.disc.core u = (C₀ k hk i).disc.core u) ∧
        (∀ u v, u ≠ v → D.disc.core u = D.disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) u.1 v.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite ∧
        (∀ x y z, x ≠ y → x ≠ z → y ≠ z → D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z) ∧
        discSelfInterSignSum P.orient D.disc = 0 := by
    intro k hk i
    obtain ⟨rc, hrc, hCcol⟩ := hCol k hk i
    obtain ⟨D, _, hOp, _, hCo, _, hS, hF, hT, hB⟩ :=
      swarm_crossShell_thinProper_preserves_balance P.orient (C₀ k hk i) hV_open
        (hCore k hk i) rc hrc (hCcol) (hSign k hk i) (hFin k hk i) (hNT k hk i)
    exact ⟨D, hOp, hCo, hS, hF, hT, hB.trans (hBal k hk i)⟩
  choose C' hC'op hC'co hC'sign hC'fin hC'nt hC'bal using hThin_ex
  refine ⟨C', ?_, ?_, ?_, ?_, hC'sign, hC'fin, hC'nt, hC'bal⟩
  · intro k hk i
    exact (sepCap_range_subset_open_union_boundary (C' k hk i)).trans
      (union_subset ((hC'op k hk i).trans sdiff_subset)
        ((height2CapBoundary_subset_crossShellExtCoreBody (G_W k) i).trans (hU_coreBody k hk)))
  · intro k hk i l
    exact Set.disjoint_left.mpr fun _ hx hB => (hC'op k hk i hx).2 (mem_iUnion.mpr ⟨l, hB⟩)
  · intro k₁ hk₁ i₁ k₂ hk₂ i₂ hne
    rw [show range (C' k₁ hk₁ i₁).disc.core = range (C₀ k₁ hk₁ i₁).disc.core from
        congrArg range (funext (hC'co k₁ hk₁ i₁)),
      show range (C' k₂ hk₂ i₂).disc.core = range (C₀ k₂ hk₂ i₂).disc.core from
        congrArg range (funext (hC'co k₂ hk₂ i₂))]
    exact hPair k₁ hk₁ i₁ k₂ hk₂ i₂ hne
  · intro k hk i
    rw [show range (C' k hk i).disc.core = range (C₀ k hk i).disc.core from
      congrArg range (funext (hC'co k hk i))]
    exact hZ k hk i

/-- **Two-Round Parallel Cross-Shell Separation Engine (`swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly`)**:
Turns ANY `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` plus `CrossShellEvenOnlyBalancedSepHyp Q`
into a literal **`Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`** via:
- Step 0: Simultaneous exterior collar standardization (`exists_standardizedExtCollars`) on every grope;
- Round 0: All even shells `2q` separated in parallel inside `U_even q` (odd shells untouched!);
- Cross-parity normal thinning (`PartitionThin4D.sepV3_thinEvenOdd_of_coreClear`, preserving
  standardized exterior collars on every odd cap via `crossShell_shrink_collar_width`!);
- Full-clear pairwise-disjoint odd open rooms `V_odd q` via `sepLocallyFinite_disjointOpen`;
- Round 1: All odd shells `2q + 1` separated in parallel inside `V_odd q`;
- Packaging via `sepBalancedCaps_of_local_surgery`! -/
theorem swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly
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
    (hEvenOnly : CrossShellEvenOnlyBalancedSepHyp Q) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  -- Step 0: Simultaneously standardize exterior collars & within-grope full frames on EVERY grope `k`!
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
  -- Step 1 (Round 0): All even shells `2 * q` separated in parallel inside `U_even q`!
  let E_even (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q}
  let U_even (q : ℕ) : Set M :=
    (r ⁻¹' sepEvenBand δ_out q ∩ OG.obstacleWExtᶜ) \ (ForeignBodies (E_even q) ∪ AllDuals)
  let Z_odd_all : Set M :=
    ⋃ l : {l : OG.κ // sepGropeShell OG l % 2 = 1},
      ⋃ i : Height2CapIndex (G_W l.1), range ((B_std l.1).cap i).disc.framing
  have hZodd_closed : IsClosed Z_odd_all :=
    ((hNlf.comp_injective Subtype.val_injective).subset fun l =>
      iUnion_subset fun i => (B_std l.1).cap_sub i).isClosed_iUnion fun l =>
        (isCompact_iUnion fun i => isCompact_range ((B_std l.1).cap i).disc.framing.continuous).isClosed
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
        (∀ k hk i, Disjoint (range (C_E k hk i).disc.core) Z_odd_all) ∧
        (∀ k hk i (u v : ClosedD2), u ≠ v → (C_E k hk i).disc.core u = (C_E k hk i).disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_E k hk i).disc)
            (discCoreMap4D (C_E k hk i).disc) u.1 v.1 ≠ 0) ∧
        (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          (C_E k hk i).disc.core p.1 = (C_E k hk i).disc.core p.2}.Finite) ∧
        (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
          (C_E k hk i).disc.core x = (C_E k hk i).disc.core y →
          (C_E k hk i).disc.core x ≠ (C_E k hk i).disc.core z) ∧
        (∀ k hk i, discSelfInterSignSum P.orient (C_E k hk i).disc = 0) := fun q =>
    hEvenOnly (E_even q) (sepGropeShell_fiber_finite hGW_sub hNlf (2 * q))
      (U_even q) (hUeven_open q)
      (Set.disjoint_left.mpr fun _ hx hobs => hx.1.2 hobs)
      (fun l => Set.disjoint_left.mpr fun _ hx hd => hx.2 (Or.inr (mem_iUnion.mpr ⟨l, hd⟩)))
      (fun l hl => Set.disjoint_left.mpr fun _ hx hb => hx.2 (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩)))
      (fun k hk x hx => by
        have hkb : x ∈ r ⁻¹' sepEvenBand δ_out q := by
          have hb := hN₀_band k (hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
            (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hx)))
          change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
          rwa [show sepGropeShell OG k = 2 * q from hk, cs_sepShellBand_even_eq] at hb
        refine ⟨⟨hkb, Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
          hN₀_disj hN₀_outer hN₀_other hGW_sub k) hx⟩, ?_⟩
        rintro (hF | hD)
        · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
          exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw
            (fun h => hl (by subst h; exact hk))) hx hxl
        · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
          exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_dual Q k l) hx hxl)
      Z_odd_all hZodd_closed
      (fun k hk => Set.disjoint_left.mpr fun x hxz hxc => by
        rcases mem_iUnion.mp hxz with ⟨⟨l, hlo⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨i, hxi⟩
        have hlk : l ≠ k := fun h => by
          have hke : sepGropeShell OG k = 2 * q := hk
          rw [h, hke] at hlo; omega
        exact Set.disjoint_left.mp ((B_std l).cap_foreign_body i k hlk) hxi
          (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hxc))
      (fun k _ i => (B_std k).cap i)
      (fun k _ i => δ_std k i) (fun k _ i => Λ_std k i)
      (fun k _ i => hColBnd k i) (fun k _ i => hColEq k i)
      (fun k _ => hB_pw k)
      (fun k hk i x hx => by
        have hkb : x ∈ r ⁻¹' sepEvenBand δ_out q := by
          have hb := hN₀_band k ((B_std k).cap_sub i hx)
          change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
          rwa [show sepGropeShell OG k = 2 * q from hk, cs_sepShellBand_even_eq] at hb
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
  choose C_E hE_sub hE_open hE_pair hE_Z hE_sign hE_fin hE_nt hE_bal using hRound0_ex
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
      have hxU := hE_sub (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega) i hx
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega, cs_sepShellBand_even_eq]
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
    fun k i => cs_cap_range_subset_enlargedNhd hBody_pw (C_mid k i)
      (hCmid_band k i) (hCmid_ext k i) (hCmid_open k i)
  have hCmid_EO_core : ∀ k l, sepGropeShell OG k % 2 = 0 → sepGropeShell OG l % 2 = 1 → ∀ i j,
      Disjoint (range (C_mid k i).disc.core) (range (C_mid l j).disc.core) := by
    intro k l hk hl i j
    dsimp only [C_mid]
    rw [dite_eq_left hk, dite_eq_right (by omega : sepGropeShell OG l % 2 ≠ 0)]
    refine (hE_Z (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega) i).mono_right ?_
    exact ((B_std l).cap j).disc.range_core_subset.trans
      ((subset_iUnion (fun t => range ((B_std l).cap t).disc.framing) j).trans
        (subset_iUnion (fun m : {m // sepGropeShell OG m % 2 = 1} =>
          ⋃ t, range ((B_std m.1).cap t).disc.framing) ⟨l, hl⟩))
  -- Step 2: Cross-parity normal thinning (`PartitionThin4D.sepV3_thinEvenOdd_of_coreClear`)!
  obtain ⟨C_th, hTh_EO, _hTh_lf, hTh_sub, hTh_open, hTh_coreMap, hTh_core, hTh_col⟩ :=
    sepV3_thinEvenOdd_of_coreClear hBody_pw C_mid
      (cs_locallyFinite_capFamily hNsep_lf C_mid hCmid_enlarged) hCmid_open hCmid_EO_core
  let Z₀ : Set M := ⋃ k : {k // sepGropeShell OG k % 2 = 0},
    ⋃ i : Height2CapIndex (G_W k.1), range (C_th k.1 i).disc.framing
  have hZ₀_closed : IsClosed Z₀ :=
    sepEvenOutput_isClosed (sepEnlargedNhd OG N₀ G_W) hNsep_lf (fun k i => C_th k.1 i)
      (fun k i => (hTh_sub k.1 i).trans (hCmid_enlarged k.1 i))
  -- Step 3: Pairwise-disjoint full-clear open rooms `V_odd q` around odd core bodies + odd thinned frames!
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
    rw [Set.disjoint_left]
    intro x hx1 hx2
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
      rwa [show sepGropeShell OG k = 2 * q + 1 from hk, cs_sepShellBand_odd_eq] at hb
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
        exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody_pw (C_th l i)
          (fun m => (hCmid_open l i m).mono_left (hTh_open l i)) hlk)
          hxi (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hxB)
    · rcases mem_iUnion.mp hxC with ⟨i, hxi⟩
      refine ⟨⟨hband, hCmid_ext k i (hTh_sub k i hxi)⟩, ?_⟩
      rintro ((hF | hD) | hZ)
      · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
        exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody_pw (C_th k i)
          (fun m => (hCmid_open k i m).mono_left (hTh_open k i)) (fun h => hl (by subst h; exact hk))) hxi hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (hCmid_dual k i l) (hTh_sub k i hxi) hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hle⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨j, hxj⟩
        exact Set.disjoint_left.mp (hTh_EO l k hle hko j i) hxj hxi
  obtain ⟨V_odd, hVodd_open, hA_V, hV_U, hV_pw⟩ :=
    sepLocallyFinite_disjointOpen A_odd U_odd hAodd_cpt hAodd_lf hAodd_pw hUodd_open hAodd_sub_Uodd
  -- Step 4 (Round 1): All odd shells `2 * q + 1` separated in parallel inside `V_odd q`!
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
      hEvenOnly (E_odd q) (sepGropeShell_fiber_finite hGW_sub hNlf (2 * q + 1))
        (V_odd q) (hVodd_open q)
        (Set.disjoint_left.mpr fun _ hx hobs => (hV_U q hx).1.2 hobs)
        (fun l => Set.disjoint_left.mpr fun _ hx hd => (hV_U q hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))))
        (fun l hl => Set.disjoint_left.mpr fun _ hx hb =>
          (hV_U q hx).2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩))))
        (fun k hk x hx => hA_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inl hx⟩))
        ∅ isClosed_empty (fun _ _ => Set.empty_disjoint _)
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
          rw [cs_coreMap_balance_eq P.orient (hTh_coreMap k i)]
          dsimp only [C_mid]; rw [dite_eq_right hne0]
          exact (B_std k).cap_balance i)
    exact ⟨C_O, h1, h2, h3, h5, h6, h7, h8⟩
  choose C_O hO_sub hO_open hO_pair hO_sign hO_fin hO_nt hO_bal using hRound1_ex
  -- Step 5: Assemble combined family into `V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)`!
  let C_final : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 2 = 0 then C_th k i
      else C_O (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega) i
  apply sepBalancedCaps_of_local_surgery Q hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other
    hBody_pw hInner_GW hNlf C_final
  · intro k i x hx; dsimp only [C_final] at hx; split_ifs at hx with h0
    · exact hCmid_band k i (hTh_sub k i (image_subset_range _ _ hx))
    · change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega, cs_sepShellBand_odd_eq]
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
      · exact ((cs_sepEvenBand_disjoint δ_out hq).preimage r).mono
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
    · refine (hE_fin (sepGropeShell OG k / 2) k (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega) i).subset fun ⟨u, v⟩ ⟨huv, hEq⟩ => ⟨huv, ?_⟩
      rw [hTh_core k i u, hTh_core k i v] at hEq
      dsimp only [C_mid] at hEq; rwa [dite_eq_left h0] at hEq
    · exact hO_fin _ _ _ _
  · intro k i x y z hxy hxz hyz hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hTh_core k i x, hTh_core k i y] at hEq; rw [hTh_core k i x, hTh_core k i z]
      dsimp only [C_mid] at hEq ⊢; rw [dite_eq_left h0] at hEq ⊢
      exact hE_nt _ _ _ _ x y z hxy hxz hyz hEq
    · exact hO_nt _ _ _ _ x y z hxy hxz hyz hEq
  · intro k i; dsimp only [C_final]; split_ifs with h0
    · rw [cs_coreMap_balance_eq P.orient (hTh_coreMap k i)]
      dsimp only [C_mid]; rw [dite_eq_left h0]
      exact hE_bal _ _ _ _
    · exact hO_bal _ _ _ _

/-- Core-level two-round parallel cross-shell separation corollary via `ProperThin4D`. -/
theorem swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_coreLevel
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
    (hCoreHyp : CrossShellEvenOnlyCoreSepHyp Q) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) :=
  swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly Q hN₀_disj hN₀_small hGW_sub
    hGW_int hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B
    (crossShellEvenOnly_of_coreLevel hGW_sub hNlf hCoreHyp)

end TwoRoundEvenOnly

/-! ## Part 4 — Three-Pass Mod-4 Cross-Shell Separation Engine & `P1BHeight2CoreCapSeparationV3_v2` Bridges -/

section ThreePassGlobalEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **General Three-Pass Pure Cross-Index Balanced Separation Obligation
(`CrossShellThreePassBalancedSepHyp Q`)**:
Takes already-balanced (`discSelfInterSignSum = 0`), self-transverse, finite, triple-free caps
on a finite active set `E` and disjoint adjacent-shell neighbor sets `L_minus, L_plus`, allowing
neighbor caps `k ∈ L_minus ∪ L_plus` to be modified strictly inside `U_amb` while preserving
balance, finiteness, triple-freeness, self-transversality, and `L_minus`-vs-`L_plus` core
disjointness. -/
def CrossShellThreePassBalancedSepHyp (Q : P1BGeometricHandoffV3 OG N₀ G_W) : Prop :=
  ∀ (E L_minus L_plus : Set OG.κ)
    (_hE_fin : E.Finite) (_hLm_fin : L_minus.Finite) (_hLp_fin : L_plus.Finite)
    (_hE_Lm : Disjoint E L_minus) (_hE_Lp : Disjoint E L_plus) (_hLm_Lp : Disjoint L_minus L_plus)
    (U_amb : Set M) (_hU_open : IsOpen U_amb)
    (_hU_ext : Disjoint U_amb OG.obstacleWExt)
    (_hU_dual : ∀ l, Disjoint U_amb (range (Q.dual l).framing))
    (_hU_foreign : ∀ l, l ∉ E → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hU_coreBody : ∀ k ∈ E, crossShellExtCoreBody (G_W k) ⊆ U_amb)
    (C : ∀ k : OG.κ, k ∈ E ∪ L_minus ∪ L_plus →
      ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i))
    (_hC_E_sub : ∀ k (hk : k ∈ E) i, range (C k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_amb)
    (_hC_open_body : ∀ k hk i l,
      Disjoint ((C k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (_hC_dual : ∀ k hk i l, Disjoint (range (C k hk i).disc.framing) (range (Q.dual l).framing))
    (_hC_sign : ∀ k hk i (x y : ClosedD2), x ≠ y → (C k hk i).disc.core x = (C k hk i).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (C k hk i).disc)
        (discCoreMap4D (C k hk i).disc) x.1 y.1 ≠ 0)
    (_hC_fin : ∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (C k hk i).disc.core p.1 = (C k hk i).disc.core p.2}.Finite)
    (_hC_nt : ∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C k hk i).disc.core x = (C k hk i).disc.core y →
      (C k hk i).disc.core x ≠ (C k hk i).disc.core z)
    (_hC_bal : ∀ k hk i, discSelfInterSignSum P.orient (C k hk i).disc = 0)
    (_hC_L_disj : ∀ k₁ (hk₁ : k₁ ∈ L_minus) k₂ (hk₂ : k₂ ∈ L_plus) i₁ i₂,
      Disjoint
        (range (C k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
        (range (C k₂ (Or.inr hk₂) i₂).disc.core)),
    ∃ C' : ∀ k : OG.κ, k ∈ E ∪ L_minus ∪ L_plus →
        ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ k (hk : k ∈ E) i, range (C' k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_amb) ∧
      (∀ k hk i (p : StandardHandle), k ∉ E → (C k hk i).disc.framing p ∉ U_amb →
        (C' k hk i).disc.framing p = (C k hk i).disc.framing p) ∧
      (∀ k hk i (p : StandardHandle), k ∉ E → (C' k hk i).disc.framing p ≠ (C k hk i).disc.framing p →
        (C' k hk i).disc.framing p ∈ U_amb) ∧
      (∀ k hk i l,
        Disjoint ((C' k hk i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k hk i l, Disjoint (range (C' k hk i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ k₁ (hk₁ : k₁ ∈ E) i₁ k₂ (hk₂ : k₂ ∈ E) i₂,
        (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
        Disjoint
          (range (C' k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
          (range (C' k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
      (∀ k₁ (hk₁ : k₁ ∈ E) i₁ k₂ hk₂ i₂, k₂ ∉ E →
        Disjoint
          (range (C' k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
          (range (C' k₂ hk₂ i₂).disc.core)) ∧
      (∀ k₁ (hk₁ : k₁ ∈ L_minus) k₂ (hk₂ : k₂ ∈ L_plus) i₁ i₂,
        Disjoint
          (range (C' k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
          (range (C' k₂ (Or.inr hk₂) i₂).disc.core)) ∧
      (∀ k hk i (x y : ClosedD2), x ≠ y → (C' k hk i).disc.core x = (C' k hk i).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (C' k hk i).disc)
          (discCoreMap4D (C' k hk i).disc) x.1 y.1 ≠ 0) ∧
      (∀ k hk i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (C' k hk i).disc.core p.1 = (C' k hk i).disc.core p.2}.Finite) ∧
      (∀ k hk i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (C' k hk i).disc.core x = (C' k hk i).disc.core y →
        (C' k hk i).disc.core x ≠ (C' k hk i).disc.core z) ∧
      (∀ k hk i, discSelfInterSignSum P.orient (C' k hk i).disc = 0)

set_option maxHeartbeats 800000 in
/-- Global three-pass cross-index separation theorem (`swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope`):
Turns ANY `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` plus `CrossShellThreePassBalancedSepHyp Q`
into a literal **`Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`** via three
parallel chromatic passes (`4p`, `4p + 2`, `2q + 1`) separated by `sepV3_thinEvenOdd_of_coreClear`
and mod-4 odd `sepFamily_thinAcrossPartition`! -/
theorem swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hBatch : CrossShellThreePassBalancedSepHyp Q) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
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
  let E_even (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q}
  let L_minus (q : ℕ) : Set OG.κ := if q = 0 then ∅ else {k | sepGropeShell OG k = 2 * q - 1}
  let L_plus (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q + 1}
  have hE_fin (q : ℕ) : (E_even q).Finite := sepGropeShell_fiber_finite hGW_sub hNlf (2 * q)
  have hLm_fin (q : ℕ) : (L_minus q).Finite := by
    dsimp only [L_minus]; split_ifs
    · exact finite_empty
    · exact sepGropeShell_fiber_finite hGW_sub hNlf (2 * q - 1)
  have hLp_fin (q : ℕ) : (L_plus q).Finite := sepGropeShell_fiber_finite hGW_sub hNlf (2 * q + 1)
  have hE_Lm (q : ℕ) : Disjoint (E_even q) (L_minus q) := Set.disjoint_left.mpr fun k hk hm => by
    dsimp only [L_minus] at hm; split_ifs at hm with hq
    · exact hm
    · change sepGropeShell OG k = 2 * q at hk; change sepGropeShell OG k = 2 * q - 1 at hm; omega
  have hE_Lp (q : ℕ) : Disjoint (E_even q) (L_plus q) := Set.disjoint_left.mpr fun k hk hp => by
    change sepGropeShell OG k = 2 * q at hk; change sepGropeShell OG k = 2 * q + 1 at hp; omega
  have hLm_Lp (q : ℕ) : Disjoint (L_minus q) (L_plus q) := Set.disjoint_left.mpr fun k hm hp => by
    dsimp only [L_minus] at hm; split_ifs at hm with hq
    · exact hm
    · change sepGropeShell OG k = 2 * q - 1 at hm; change sepGropeShell OG k = 2 * q + 1 at hp; omega
  let U_even (q : ℕ) : Set M :=
    (r ⁻¹' sepEvenBand δ_out q ∩ OG.obstacleWExtᶜ) \ (ForeignBodies (E_even q) ∪ AllDuals)
  have hU_open (q : ℕ) : IsOpen (U_even q) :=
    (((isOpen_sepEvenBand δ_out q).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff ((hForeign_closed (E_even q)).union hAllDuals_closed)
  have hU_ext (q : ℕ) : Disjoint (U_even q) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hobs => hx.1.2 hobs
  have hU_dual (q : ℕ) (l : OG.κ) : Disjoint (U_even q) (range (Q.dual l).framing) :=
    Set.disjoint_left.mpr fun _ hx hd => hx.2 (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))
  have hU_for (q : ℕ) (l : OG.κ) (hl : l ∉ E_even q) :
      Disjoint (U_even q) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
    Set.disjoint_left.mpr fun _ hx hb => hx.2 (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩))
  have hU_core (q : ℕ) (k : OG.κ) (hk : k ∈ E_even q) : crossShellExtCoreBody (G_W k) ⊆ U_even q := by
    intro x hx
    have hkb : x ∈ r ⁻¹' sepEvenBand δ_out q := by
      have hb := hN₀_band k (hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
        (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hx)))
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
      rwa [show sepGropeShell OG k = 2 * q from hk, cs_sepShellBand_even_eq] at hb
    refine ⟨⟨hkb, Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
      hN₀_disj hN₀_outer hN₀_other hGW_sub k) hx⟩, ?_⟩
    rintro (hF | hD)
    · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
      exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw
        (fun h => hl (by subst h; exact hk))) hx hxl
    · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
      exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_dual Q k l) hx hxl
  have hB_in_U (q : ℕ) (k : OG.κ) (hk : k ∈ E_even q) (i : Height2CapIndex (G_W k)) :
      range ((B k).cap i).disc.framing ⊆ U_even q := by
    intro x hx
    have hkb : x ∈ r ⁻¹' sepEvenBand δ_out q := by
      have hb := hN₀_band k ((B k).cap_sub i hx)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
      rwa [show sepGropeShell OG k = 2 * q from hk, cs_sepShellBand_even_eq] at hb
    refine ⟨⟨hkb, (B k).range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub i hx⟩, ?_⟩
    rintro (hF | hD)
    · rcases mem_iUnion.mp hF with ⟨⟨l, hl⟩, hxl⟩
      exact Set.disjoint_left.mp ((B k).cap_foreign_body i l (fun h => hl (by subst h; exact hk))) hx hxl
    · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
      exact Set.disjoint_left.mp ((B k).cap_dual i l) hx hxl
  have hB_ext (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      range ((B k).cap i).disc.framing ⊆ OG.obstacleWExtᶜ :=
    (B k).range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub i
  -- Pass 1 (Round 0A): shells `4 * p` (`q = 2 * p`) in parallel!
  have hP1_ex : ∀ p : ℕ,
      ∃ C₁ : ∀ k, k ∈ E_even (2 * p) ∪ L_minus (2 * p) ∪ L_plus (2 * p) →
          ∀ i, SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k (hk : k ∈ E_even (2 * p)) i, range (C₁ k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_even (2 * p)) ∧
        (∀ k hk i p₀, k ∉ E_even (2 * p) → ((B k).cap i).disc.framing p₀ ∉ U_even (2 * p) →
          (C₁ k hk i).disc.framing p₀ = ((B k).cap i).disc.framing p₀) ∧
        (∀ k hk i p₀, k ∉ E_even (2 * p) → (C₁ k hk i).disc.framing p₀ ≠ ((B k).cap i).disc.framing p₀ →
          (C₁ k hk i).disc.framing p₀ ∈ U_even (2 * p)) ∧
        (∀ k hk i l, Disjoint ((C₁ k hk i).disc.framing '' {p₀ | (p₀.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k hk i l, Disjoint (range (C₁ k hk i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂, (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C₁ k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C₁ k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂, k₂ ∉ E_even (2 * p) →
          Disjoint (range (C₁ k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core) (range (C₁ k₂ hk₂ i₂).disc.core)) ∧
        (∀ k₁ hk₁ k₂ hk₂ i₁ i₂,
          Disjoint (range (C₁ k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
            (range (C₁ k₂ (Or.inr hk₂) i₂).disc.core)) ∧
        (∀ k hk i x y, x ≠ y → (C₁ k hk i).disc.core x = (C₁ k hk i).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C₁ k hk i).disc)
            (discCoreMap4D (C₁ k hk i).disc) x.1 y.1 ≠ 0) ∧
        (∀ k hk i, {q₀ : ClosedD2 × ClosedD2 | q₀.1 ≠ q₀.2 ∧
          (C₁ k hk i).disc.core q₀.1 = (C₁ k hk i).disc.core q₀.2}.Finite) ∧
        (∀ k hk i x y z, x ≠ y → x ≠ z → y ≠ z →
          (C₁ k hk i).disc.core x = (C₁ k hk i).disc.core y →
          (C₁ k hk i).disc.core x ≠ (C₁ k hk i).disc.core z) ∧
        (∀ k hk i, discSelfInterSignSum P.orient (C₁ k hk i).disc = 0) := fun p =>
    hBatch (E_even (2 * p)) (L_minus (2 * p)) (L_plus (2 * p))
      (hE_fin (2 * p)) (hLm_fin (2 * p)) (hLp_fin (2 * p))
      (hE_Lm (2 * p)) (hE_Lp (2 * p)) (hLm_Lp (2 * p))
      (U_even (2 * p)) (hU_open (2 * p)) (hU_ext (2 * p)) (hU_dual (2 * p))
      (hU_for (2 * p)) (hU_core (2 * p))
      (fun k _ i => (B k).cap i) (hB_in_U (2 * p))
      (fun k _ i l => (B k).cap_open_body i l) (fun k _ i l => (B k).cap_dual i l)
      (fun k _ i => (B k).cap_sign i) (fun k _ i => (B k).cap_finite i)
      (fun k _ i => (B k).cap_no_triple i) (fun k _ i => (B k).cap_balance i)
      (fun k₁ hk₁ k₂ hk₂ i₁ i₂ => by
        dsimp only [L_minus] at hk₁; split_ifs at hk₁ with hp0
        · exact hk₁.elim
        · change sepGropeShell OG k₁ = 2 * (2 * p) - 1 at hk₁
          change sepGropeShell OG k₂ = 2 * (2 * p) + 1 at hk₂
          exact (sepV3_originalOddNhd_disjoint hN₀_small hGW_sub (by omega) (by omega) (by omega)).mono
            (((B k₁).cap i₁).disc.range_core_subset.trans ((B k₁).cap_sub i₁))
            (((B k₂).cap i₂).disc.range_core_subset.trans ((B k₂).cap_sub i₂)))
  choose C_P1 hP1_sub hP1_fix hP1_mod hP1_open hP1_dual hP1_EE hP1_EL hP1_LL
    hP1_sign hP1_fin hP1_nt hP1_bal using hP1_ex
  -- Global post-Pass-1 family `C₁` (modifies `4p`, `4p+1`, `4p+3`; leaves `4p+2` untouched!)
  let C₁ : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) := fun k i =>
    if h0 : sepGropeShell OG k % 4 = 0 then
      C_P1 (sepGropeShell OG k / 4) k (Or.inl (Or.inl (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) by omega))) i
    else if h1 : sepGropeShell OG k % 4 = 1 then
      C_P1 (sepGropeShell OG k / 4) k (Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) + 1 by omega)) i
    else if h3 : sepGropeShell OG k % 4 = 3 then
      C_P1 (sepGropeShell OG k / 4 + 1) k (Or.inl (Or.inr (by
        dsimp only [L_minus]; rw [ite_eq_right (by omega : 2 * (sepGropeShell OG k / 4 + 1) ≠ 0)]
        change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4 + 1)) - 1; omega))) i
    else (B k).cap i
  have hC1_open (k : OG.κ) (i : Height2CapIndex (G_W k)) (l : OG.κ) :
      Disjoint ((C₁ k i).disc.framing '' {p₀ | (p₀.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    dsimp only [C₁]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hP1_open _ _ _ _ _
    · rw [dite_eq_right h0]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP1_open _ _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP1_open _ _ _ _ _
        · rw [dite_eq_right h3]; exact (B k).cap_open_body i l
  have hC1_dual (k : OG.κ) (i : Height2CapIndex (G_W k)) (l : OG.κ) :
      Disjoint (range (C₁ k i).disc.framing) (range (Q.dual l).framing) := by
    dsimp only [C₁]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hP1_dual _ _ _ _ _
    · rw [dite_eq_right h0]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP1_dual _ _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP1_dual _ _ _ _ _
        · rw [dite_eq_right h3]; exact (B k).cap_dual i l
  have hC1_sign (k : OG.κ) (i : Height2CapIndex (G_W k)) (x y : ClosedD2) (hxy : x ≠ y)
      (hEq : (C₁ k i).disc.core x = (C₁ k i).disc.core y) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (C₁ k i).disc)
        (discCoreMap4D (C₁ k i).disc) x.1 y.1 ≠ 0 := by
    dsimp only [C₁] at hEq ⊢
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0] at hEq ⊢; exact hP1_sign _ _ _ _ x y hxy hEq
    · rw [dite_eq_right h0] at hEq ⊢; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1] at hEq ⊢; exact hP1_sign _ _ _ _ x y hxy hEq
      · rw [dite_eq_right h1] at hEq ⊢; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3] at hEq ⊢; exact hP1_sign _ _ _ _ x y hxy hEq
        · rw [dite_eq_right h3] at hEq ⊢; exact (B k).cap_sign i x y hxy hEq
  have hC1_fin (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      {q₀ : ClosedD2 × ClosedD2 | q₀.1 ≠ q₀.2 ∧ (C₁ k i).disc.core q₀.1 = (C₁ k i).disc.core q₀.2}.Finite := by
    dsimp only [C₁]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hP1_fin _ _ _ _
    · rw [dite_eq_right h0]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP1_fin _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP1_fin _ _ _ _
        · rw [dite_eq_right h3]; exact (B k).cap_finite i
  have hC1_nt (k : OG.κ) (i : Height2CapIndex (G_W k)) (x y z : ClosedD2)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hEq : (C₁ k i).disc.core x = (C₁ k i).disc.core y) :
      (C₁ k i).disc.core x ≠ (C₁ k i).disc.core z := by
    dsimp only [C₁] at hEq ⊢
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0] at hEq ⊢; exact hP1_nt _ _ _ _ x y z hxy hxz hyz hEq
    · rw [dite_eq_right h0] at hEq ⊢; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1] at hEq ⊢; exact hP1_nt _ _ _ _ x y z hxy hxz hyz hEq
      · rw [dite_eq_right h1] at hEq ⊢; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3] at hEq ⊢; exact hP1_nt _ _ _ _ x y z hxy hxz hyz hEq
        · rw [dite_eq_right h3] at hEq ⊢; exact (B k).cap_no_triple i x y z hxy hxz hyz hEq
  have hC1_bal (k : OG.κ) (i : Height2CapIndex (G_W k)) :
      discSelfInterSignSum P.orient (C₁ k i).disc = 0 := by
    dsimp only [C₁]
    by_cases h0 : sepGropeShell OG k % 4 = 0
    · rw [dite_eq_left h0]; exact hP1_bal _ _ _ _
    · rw [dite_eq_right h0]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP1_bal _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP1_bal _ _ _ _
        · rw [dite_eq_right h3]; exact (B k).cap_balance i
  -- Location bounds after Pass 1 for odd shells `4p+1` and `4p+3`:
  have hC1_odd1_rng {k : OG.κ} {p : ℕ} (hk : sepGropeShell OG k = 4 * p + 1) (i) :
      range (C₁ k i).disc.framing ⊆ N₀ k ∪ U_even (2 * p) := by
    rintro _ ⟨u, rfl⟩
    dsimp only [C₁]
    rw [dite_eq_right (by omega : sepGropeShell OG k % 4 ≠ 0),
      dite_eq_left (by omega : sepGropeShell OG k % 4 = 1)]
    have hdiv : sepGropeShell OG k / 4 = p := by omega
    have hmem : k ∈ E_even (2 * (sepGropeShell OG k / 4)) ∪ L_minus (2 * (sepGropeShell OG k / 4)) ∪
        L_plus (2 * (sepGropeShell OG k / 4)) :=
      Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) + 1 by omega)
    by_cases he : (C_P1 (sepGropeShell OG k / 4) k hmem i).disc.framing u = ((B k).cap i).disc.framing u
    · left; rw [he]; exact (B k).cap_sub i ⟨u, rfl⟩
    · right
      have hm := hP1_mod (sepGropeShell OG k / 4) k hmem i u
        (by intro hE; change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) at hE; omega) he
      exact (congrArg (fun t => U_even (2 * t)) hdiv).subset hm
  have hC1_odd3_rng {k : OG.κ} {p : ℕ} (hk : sepGropeShell OG k = 4 * p + 3) (i) :
      range (C₁ k i).disc.framing ⊆ N₀ k ∪ U_even (2 * (p + 1)) := by
    rintro _ ⟨u, rfl⟩
    dsimp only [C₁]
    rw [dite_eq_right (by omega : sepGropeShell OG k % 4 ≠ 0),
      dite_eq_right (by omega : sepGropeShell OG k % 4 ≠ 1),
      dite_eq_left (by omega : sepGropeShell OG k % 4 = 3)]
    have hdiv : sepGropeShell OG k / 4 + 1 = p + 1 := by omega
    have hmem : k ∈ E_even (2 * (sepGropeShell OG k / 4 + 1)) ∪ L_minus (2 * (sepGropeShell OG k / 4 + 1)) ∪
        L_plus (2 * (sepGropeShell OG k / 4 + 1)) :=
      Or.inl (Or.inr (by
        dsimp only [L_minus]; rw [ite_eq_right (by omega : 2 * (sepGropeShell OG k / 4 + 1) ≠ 0)]
        change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4 + 1)) - 1; omega))
    by_cases he : (C_P1 (sepGropeShell OG k / 4 + 1) k hmem i).disc.framing u = ((B k).cap i).disc.framing u
    · left; rw [he]; exact (B k).cap_sub i ⟨u, rfl⟩
    · right
      have hm := hP1_mod (sepGropeShell OG k / 4 + 1) k hmem i u
        (by intro hE; change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4 + 1)) at hE; omega) he
      exact (congrArg (fun t => U_even (2 * t)) hdiv).subset hm
  have hC1_odd_band {k : OG.κ} (hk : sepGropeShell OG k % 2 = 1) (i) :
      range (C₁ k i).disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := by
    by_cases h1 : sepGropeShell OG k % 4 = 1
    · set p := sepGropeShell OG k / 4
      refine (hC1_odd1_rng (p := p) (by omega) i).trans (union_subset (hN₀_band k) fun x hx => ?_)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (2 * p) + 1 by omega, cs_sepShellBand_odd_eq]
      exact sepEvenBand_subset_sepOddBand_left δ_out (2 * p) hx.1.1
    · set p := sepGropeShell OG k / 4
      refine (hC1_odd3_rng (p := p) (by omega) i).trans (union_subset (hN₀_band k) fun x hx => ?_)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (2 * p + 1) + 1 by omega, cs_sepShellBand_odd_eq]
      have : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
      rw [this] at hx
      exact sepEvenBand_subset_sepOddBand_right δ_out (2 * p + 1) hx.1.1
  have hC1_odd_ext {k : OG.κ} (hk : sepGropeShell OG k % 2 = 1) (i) :
      range (C₁ k i).disc.framing ⊆ OG.obstacleWExtᶜ := by
    rintro _ ⟨u, rfl⟩
    dsimp only [C₁]
    rw [dite_eq_right (by omega : sepGropeShell OG k % 4 ≠ 0)]
    by_cases h1 : sepGropeShell OG k % 4 = 1
    · rw [dite_eq_left h1]
      have hmem : k ∈ E_even (2 * (sepGropeShell OG k / 4)) ∪ L_minus (2 * (sepGropeShell OG k / 4)) ∪
          L_plus (2 * (sepGropeShell OG k / 4)) :=
        Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) + 1 by omega)
      by_cases he : (C_P1 (sepGropeShell OG k / 4) k hmem i).disc.framing u =
          ((B k).cap i).disc.framing u
      · rw [he]; exact hB_ext k i ⟨u, rfl⟩
      · exact (hP1_mod (sepGropeShell OG k / 4) k hmem i u (by
          intro hE; change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) at hE; omega) he).1.2
    · rw [dite_eq_right h1, dite_eq_left (by omega : sepGropeShell OG k % 4 = 3)]
      have hmem : k ∈ E_even (2 * (sepGropeShell OG k / 4 + 1)) ∪ L_minus (2 * (sepGropeShell OG k / 4 + 1)) ∪
          L_plus (2 * (sepGropeShell OG k / 4 + 1)) :=
        Or.inl (Or.inr (by
          dsimp only [L_minus]; rw [ite_eq_right (by omega : 2 * (sepGropeShell OG k / 4 + 1) ≠ 0)]
          change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4 + 1)) - 1; omega))
      by_cases he : (C_P1 (sepGropeShell OG k / 4 + 1) k hmem i).disc.framing u =
          ((B k).cap i).disc.framing u
      · rw [he]; exact hB_ext k i ⟨u, rfl⟩
      · exact (hP1_mod (sepGropeShell OG k / 4 + 1) k hmem i u (by
          intro hE; change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4 + 1)) at hE; omega) he).1.2
  -- Distinct odd shells are STILL pairwise core-disjoint after Pass 1!
  have hC1_odd_disj {k₁ k₂ : OG.κ} (h1 : sepGropeShell OG k₁ % 2 = 1) (h2 : sepGropeShell OG k₂ % 2 = 1)
      (hne : sepGropeShell OG k₁ ≠ sepGropeShell OG k₂) (i₁ i₂) :
      Disjoint (range (C₁ k₁ i₁).disc.core) (range (C₁ k₂ i₂).disc.core) := by
    have hCP1_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
        a = b → C_P1 a k ha i = C_P1 b k hb i := by rintro a b k ha hb i rfl; rfl
    have hAux : ∀ {a b : OG.κ}, sepGropeShell OG a % 2 = 1 → sepGropeShell OG b % 2 = 1 →
        sepGropeShell OG a < sepGropeShell OG b → ∀ ia ib,
        Disjoint (range (C₁ a ia).disc.core) (range (C₁ b ib).disc.core) := by
      intro a b ha hb hlt ia ib
      by_cases hfar : sepGropeShell OG a + 2 < sepGropeShell OG b
      · exact ((sepShellBand_disjoint_of_last_lt_first δ_out (by
          unfold sepShellLast sepShellFirst; omega)).preimage r).mono
          ((C₁ a ia).disc.range_core_subset.trans (hC1_odd_band ha ia))
          ((C₁ b ib).disc.range_core_subset.trans (hC1_odd_band hb ib))
      · have hstep : sepGropeShell OG b = sepGropeShell OG a + 2 := by omega
        by_cases ha3 : sepGropeShell OG a % 4 = 3
        · -- `a = 4p + 3`, `b = 4(p+1) + 1`: SAME Pass-1 batch `p + 1` (`L_minus` vs `L_plus`)!
          set p := sepGropeShell OG a / 4
          have hap : sepGropeShell OG a = 4 * p + 3 := by omega
          have hbp : sepGropeShell OG b = 4 * (p + 1) + 1 := by omega
          have hm1 : a ∈ L_minus (2 * (p + 1)) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            change sepGropeShell OG a = 2 * (2 * (p + 1)) - 1; omega
          have hm2 : b ∈ L_plus (2 * (p + 1)) := by
            change sepGropeShell OG b = 2 * (2 * (p + 1)) + 1; omega
          have hEa : C₁ a ia = C_P1 (p + 1) a (Or.inl (Or.inr hm1)) ia := by
            dsimp only [C₁]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ha3]
          have hEb : C₁ b ib = C_P1 (p + 1) b (Or.inr hm2) ib := by
            dsimp only [C₁]
            rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            exact hCP1_eq (by omega)
          rw [hEa, hEb]
          exact hP1_LL (p + 1) a hm1 b hm2 ia ib
        · -- `a = 4p + 1`, `b = 4p + 3`: `N₀ a ∪ U_even (2p)` disjoint from `N₀ b ∪ U_even (2(p+1))`!
          set p := sepGropeShell OG a / 4
          have hap : sepGropeShell OG a = 4 * p + 1 := by omega
          have hbp : sepGropeShell OG b = 4 * p + 3 := by omega
          refine (Disjoint.union_left
            (Disjoint.union_right
              (sepV3_originalOddNhd_disjoint hN₀_small hGW_sub ha hb (by omega))
              (by
                refine ((sepShellBand_disjoint_of_last_lt_first δ_out (m := 4 * p + 1)
                  (n := 2 * (2 * (p + 1))) (by unfold sepShellLast sepShellFirst; omega)).preimage r).mono ?_ ?_
                · rw [← hap]; exact hN₀_band a
                · rw [cs_sepShellBand_even_eq]; exact sdiff_subset.trans inter_subset_left))
            (Disjoint.union_right
              (by
                refine ((sepShellBand_disjoint_of_last_lt_first δ_out (m := 2 * (2 * p))
                  (n := 4 * p + 3) (by unfold sepShellLast sepShellFirst; omega)).preimage r).mono ?_ ?_
                · rw [cs_sepShellBand_even_eq]; exact sdiff_subset.trans inter_subset_left
                · rw [← hbp]; exact hN₀_band b)
              (((cs_sepEvenBand_disjoint δ_out (by omega : 2 * p ≠ 2 * (p + 1))).preimage r).mono
                (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left)))).mono
            ((C₁ a ia).disc.range_core_subset.trans (hC1_odd1_rng hap ia))
            ((C₁ b ib).disc.range_core_subset.trans (hC1_odd3_rng hbp ib))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hAux h1 h2 hlt i₁ i₂
    · exact (hAux h2 h1 hgt i₂ i₁).symm
  -- Pass 2 (Round 0B): shells `4 * p + 2` (`q = 2 * p + 1`) in parallel!
  have hP2_ex : ∀ p : ℕ,
      ∃ C₂ : ∀ k, k ∈ E_even (2 * p + 1) ∪ L_minus (2 * p + 1) ∪ L_plus (2 * p + 1) →
          ∀ i, SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k (hk : k ∈ E_even (2 * p + 1)) i,
          range (C₂ k (Or.inl (Or.inl hk)) i).disc.framing ⊆ U_even (2 * p + 1)) ∧
        (∀ k hk i p₀, k ∉ E_even (2 * p + 1) → (C₁ k i).disc.framing p₀ ∉ U_even (2 * p + 1) →
          (C₂ k hk i).disc.framing p₀ = (C₁ k i).disc.framing p₀) ∧
        (∀ k hk i p₀, k ∉ E_even (2 * p + 1) → (C₂ k hk i).disc.framing p₀ ≠ (C₁ k i).disc.framing p₀ →
          (C₂ k hk i).disc.framing p₀ ∈ U_even (2 * p + 1)) ∧
        (∀ k hk i l, Disjoint ((C₂ k hk i).disc.framing '' {p₀ | (p₀.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k hk i l, Disjoint (range (C₂ k hk i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂, (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C₂ k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C₂ k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂, k₂ ∉ E_even (2 * p + 1) →
          Disjoint (range (C₂ k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core) (range (C₂ k₂ hk₂ i₂).disc.core)) ∧
        (∀ k₁ hk₁ k₂ hk₂ i₁ i₂,
          Disjoint (range (C₂ k₁ (Or.inl (Or.inr hk₁)) i₁).disc.core)
            (range (C₂ k₂ (Or.inr hk₂) i₂).disc.core)) ∧
        (∀ k hk i x y, x ≠ y → (C₂ k hk i).disc.core x = (C₂ k hk i).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C₂ k hk i).disc)
            (discCoreMap4D (C₂ k hk i).disc) x.1 y.1 ≠ 0) ∧
        (∀ k hk i, {q₀ : ClosedD2 × ClosedD2 | q₀.1 ≠ q₀.2 ∧
          (C₂ k hk i).disc.core q₀.1 = (C₂ k hk i).disc.core q₀.2}.Finite) ∧
        (∀ k hk i x y z, x ≠ y → x ≠ z → y ≠ z →
          (C₂ k hk i).disc.core x = (C₂ k hk i).disc.core y →
          (C₂ k hk i).disc.core x ≠ (C₂ k hk i).disc.core z) ∧
        (∀ k hk i, discSelfInterSignSum P.orient (C₂ k hk i).disc = 0) := fun p =>
    hBatch (E_even (2 * p + 1)) (L_minus (2 * p + 1)) (L_plus (2 * p + 1))
      (hE_fin (2 * p + 1)) (hLm_fin (2 * p + 1)) (hLp_fin (2 * p + 1))
      (hE_Lm (2 * p + 1)) (hE_Lp (2 * p + 1)) (hLm_Lp (2 * p + 1))
      (U_even (2 * p + 1)) (hU_open (2 * p + 1)) (hU_ext (2 * p + 1)) (hU_dual (2 * p + 1))
      (hU_for (2 * p + 1)) (hU_core (2 * p + 1))
      (fun k _ i => C₁ k i)
      (fun k hk i => by
        dsimp only [C₁]
        have hke : sepGropeShell OG k = 2 * (2 * p + 1) := hk
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        exact hB_in_U (2 * p + 1) k hk i)
      (fun k _ i l => hC1_open k i l) (fun k _ i l => hC1_dual k i l)
      (fun k _ i => hC1_sign k i) (fun k _ i => hC1_fin k i)
      (fun k _ i => hC1_nt k i) (fun k _ i => hC1_bal k i)
      (fun k₁ hk₁ k₂ hk₂ i₁ i₂ => by
        dsimp only [L_minus] at hk₁; rw [ite_eq_right (by omega)] at hk₁
        change sepGropeShell OG k₁ = 2 * (2 * p + 1) - 1 at hk₁
        change sepGropeShell OG k₂ = 2 * (2 * p + 1) + 1 at hk₂
        exact hC1_odd_disj (by omega) (by omega) (by omega) i₁ i₂)
  choose C_P2 hP2_sub hP2_fix hP2_mod hP2_open hP2_dual hP2_EE hP2_EL hP2_LL
    hP2_sign hP2_fin hP2_nt hP2_bal using hP2_ex
  -- Global post-Pass-2 family `C₂` (leaves `4p` untouched; updates `4p+1`, `4p+2`, `4p+3`!)
  let C₂ : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) := fun k i =>
    if h2 : sepGropeShell OG k % 4 = 2 then
      C_P2 (sepGropeShell OG k / 4) k (Or.inl (Or.inl (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) by omega))) i
    else if h1 : sepGropeShell OG k % 4 = 1 then
      C_P2 (sepGropeShell OG k / 4) k (Or.inl (Or.inr (by
        dsimp only [L_minus]; rw [ite_eq_right (by omega)]
        change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) - 1; omega))) i
    else if h3 : sepGropeShell OG k % 4 = 3 then
      C_P2 (sepGropeShell OG k / 4) k (Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) + 1 by omega)) i
    else C₁ k i
  have hC2_open (k i l) : Disjoint ((C₂ k i).disc.framing '' {p₀ | (p₀.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    dsimp only [C₂]
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2]; exact hP2_open _ _ _ _ _
    · rw [dite_eq_right h2]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP2_open _ _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP2_open _ _ _ _ _
        · rw [dite_eq_right h3]; exact hC1_open k i l
  have hC2_dual (k i l) : Disjoint (range (C₂ k i).disc.framing) (range (Q.dual l).framing) := by
    dsimp only [C₂]
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2]; exact hP2_dual _ _ _ _ _
    · rw [dite_eq_right h2]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP2_dual _ _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP2_dual _ _ _ _ _
        · rw [dite_eq_right h3]; exact hC1_dual k i l
  have hC2_sign (k i x y) (hxy : x ≠ y) (hEq : (C₂ k i).disc.core x = (C₂ k i).disc.core y) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (C₂ k i).disc)
        (discCoreMap4D (C₂ k i).disc) x.1 y.1 ≠ 0 := by
    dsimp only [C₂] at hEq ⊢
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2] at hEq ⊢; exact hP2_sign _ _ _ _ x y hxy hEq
    · rw [dite_eq_right h2] at hEq ⊢; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1] at hEq ⊢; exact hP2_sign _ _ _ _ x y hxy hEq
      · rw [dite_eq_right h1] at hEq ⊢; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3] at hEq ⊢; exact hP2_sign _ _ _ _ x y hxy hEq
        · rw [dite_eq_right h3] at hEq ⊢; exact hC1_sign k i x y hxy hEq
  have hC2_fin (k i) :
      {q₀ : ClosedD2 × ClosedD2 | q₀.1 ≠ q₀.2 ∧ (C₂ k i).disc.core q₀.1 = (C₂ k i).disc.core q₀.2}.Finite := by
    dsimp only [C₂]
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2]; exact hP2_fin _ _ _ _
    · rw [dite_eq_right h2]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP2_fin _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP2_fin _ _ _ _
        · rw [dite_eq_right h3]; exact hC1_fin k i
  have hC2_nt (k i x y z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hEq : (C₂ k i).disc.core x = (C₂ k i).disc.core y) :
      (C₂ k i).disc.core x ≠ (C₂ k i).disc.core z := by
    dsimp only [C₂] at hEq ⊢
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2] at hEq ⊢; exact hP2_nt _ _ _ _ x y z hxy hxz hyz hEq
    · rw [dite_eq_right h2] at hEq ⊢; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1] at hEq ⊢; exact hP2_nt _ _ _ _ x y z hxy hxz hyz hEq
      · rw [dite_eq_right h1] at hEq ⊢; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3] at hEq ⊢; exact hP2_nt _ _ _ _ x y z hxy hxz hyz hEq
        · rw [dite_eq_right h3] at hEq ⊢; exact hC1_nt k i x y z hxy hxz hyz hEq
  have hC2_bal (k i) : discSelfInterSignSum P.orient (C₂ k i).disc = 0 := by
    dsimp only [C₂]
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2]; exact hP2_bal _ _ _ _
    · rw [dite_eq_right h2]; by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [dite_eq_left h1]; exact hP2_bal _ _ _ _
      · rw [dite_eq_right h1]; by_cases h3 : sepGropeShell OG k % 4 = 3
        · rw [dite_eq_left h3]; exact hP2_bal _ _ _ _
        · rw [dite_eq_right h3]; exact hC1_bal k i
  have hC2_even_U {k : OG.κ} (hk : sepGropeShell OG k % 2 = 0) (i) :
      range (C₂ k i).disc.framing ⊆ U_even (sepGropeShell OG k / 2) := by
    dsimp only [C₂]
    by_cases h2 : sepGropeShell OG k % 4 = 2
    · rw [dite_eq_left h2]
      have hdiv : 2 * (sepGropeShell OG k / 4) + 1 = sepGropeShell OG k / 2 := by omega
      rw [← hdiv]
      exact hP2_sub (sepGropeShell OG k / 4) k
        (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) by omega) i
    · rw [dite_eq_right h2, dite_eq_right (by omega), dite_eq_right (by omega)]
      dsimp only [C₁]; rw [dite_eq_left (by omega : sepGropeShell OG k % 4 = 0)]
      have hdiv : 2 * (sepGropeShell OG k / 4) = sepGropeShell OG k / 2 := by omega
      rw [← hdiv]
      exact hP1_sub (sepGropeShell OG k / 4) k
        (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4)) by omega) i
  have hC2_odd_rng {k : OG.κ} (hk : sepGropeShell OG k % 2 = 1) (i) :
      range (C₂ k i).disc.framing ⊆ range (C₁ k i).disc.framing ∪ U_even (2 * (sepGropeShell OG k / 4) + 1) := by
    rintro _ ⟨u, rfl⟩
    dsimp only [C₂]; rw [dite_eq_right (by omega : sepGropeShell OG k % 4 ≠ 2)]
    by_cases h1 : sepGropeShell OG k % 4 = 1
    · rw [dite_eq_left h1]
      have hmem : k ∈ E_even (2 * (sepGropeShell OG k / 4) + 1) ∪ L_minus (2 * (sepGropeShell OG k / 4) + 1) ∪
          L_plus (2 * (sepGropeShell OG k / 4) + 1) :=
        Or.inl (Or.inr (by
          dsimp only [L_minus]; rw [ite_eq_right (by omega : 2 * (sepGropeShell OG k / 4) + 1 ≠ 0)]
          change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) - 1; omega))
      by_cases he : (C_P2 (sepGropeShell OG k / 4) k hmem i).disc.framing u = (C₁ k i).disc.framing u
      · left; rw [he]; exact ⟨u, rfl⟩
      · right; exact hP2_mod (sepGropeShell OG k / 4) k hmem i u (by
          intro hE; change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) at hE; omega) he
    · rw [dite_eq_right h1, dite_eq_left (by omega : sepGropeShell OG k % 4 = 3)]
      have hmem : k ∈ E_even (2 * (sepGropeShell OG k / 4) + 1) ∪ L_minus (2 * (sepGropeShell OG k / 4) + 1) ∪
          L_plus (2 * (sepGropeShell OG k / 4) + 1) :=
        Or.inr (show sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) + 1 by omega)
      by_cases he : (C_P2 (sepGropeShell OG k / 4) k hmem i).disc.framing u = (C₁ k i).disc.framing u
      · left; rw [he]; exact ⟨u, rfl⟩
      · right; exact hP2_mod (sepGropeShell OG k / 4) k hmem i u (by
          intro hE; change sepGropeShell OG k = 2 * (2 * (sepGropeShell OG k / 4) + 1) at hE; omega) he
  have hC2_band (k i) : range (C₂ k i).disc.framing ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) := by
    by_cases h0 : sepGropeShell OG k % 2 = 0
    · intro x hx
      have hxU := hC2_even_U h0 i hx
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      rw [show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) by omega, cs_sepShellBand_even_eq]
      exact hxU.1.1
    · have ho : sepGropeShell OG k % 2 = 1 := by omega
      refine (hC2_odd_rng ho i).trans (union_subset (hC1_odd_band ho i) fun x hx => ?_)
      change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      set p := sepGropeShell OG k / 4
      by_cases h1 : sepGropeShell OG k % 4 = 1
      · rw [show sepGropeShell OG k = 2 * (2 * p) + 1 by omega, cs_sepShellBand_odd_eq]
        exact sepEvenBand_subset_sepOddBand_right δ_out (2 * p) hx.1.1
      · rw [show sepGropeShell OG k = 2 * (2 * p + 1) + 1 by omega, cs_sepShellBand_odd_eq]
        exact sepEvenBand_subset_sepOddBand_left δ_out (2 * p + 1) hx.1.1
  have hC2_ext (k i) : range (C₂ k i).disc.framing ⊆ OG.obstacleWExtᶜ := by
    by_cases h0 : sepGropeShell OG k % 2 = 0
    · exact (hC2_even_U h0 i).trans (sdiff_subset.trans inter_subset_right)
    · have ho : sepGropeShell OG k % 2 = 1 := by omega
      exact (hC2_odd_rng ho i).trans (union_subset (hC1_odd_ext ho i) (sdiff_subset.trans inter_subset_right))
  have hC2_enlarged (k i) : range (C₂ k i).disc.framing ⊆ sepEnlargedNhd OG N₀ G_W k :=
    cs_cap_range_subset_enlargedNhd hBody_pw (C₂ k i) (hC2_band k i) (hC2_ext k i) (hC2_open k i)
  -- Helper lemmas for dependent equality on `C_P1` / `C_P2`
  have hCP1_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
      a = b → C_P1 a k ha i = C_P1 b k hb i := by rintro a b k ha hb i rfl; rfl
  have hCP2_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
      a = b → C_P2 a k ha i = C_P2 b k hb i := by rintro a b k ha hb i rfl; rfl
  -- All even caps pairwise core-disjoint after Pass 2!
  have hC2_even_pair : ∀ k₁ k₂, sepGropeShell OG k₁ % 2 = 0 → sepGropeShell OG k₂ % 2 = 0 →
      ∀ i₁ i₂, (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
      Disjoint (range (C₂ k₁ i₁).disc.core) (range (C₂ k₂ i₂).disc.core) := by
    intro k₁ k₂ h1 h2 i₁ i₂ hne
    by_cases hq : sepGropeShell OG k₁ / 2 = sepGropeShell OG k₂ / 2
    · by_cases hm : sepGropeShell OG k₁ % 4 = 2
      · set p := sepGropeShell OG k₁ / 4
        have hk1 : k₁ ∈ E_even (2 * p + 1) := by change sepGropeShell OG k₁ = 2 * (2 * p + 1); omega
        have hk2 : k₂ ∈ E_even (2 * p + 1) := by change sepGropeShell OG k₂ = 2 * (2 * p + 1); omega
        have hE1 : C₂ k₁ i₁ = C_P2 p k₁ (Or.inl (Or.inl hk1)) i₁ := by
          dsimp only [C₂]; rw [dite_eq_left hm]
        have hE2 : C₂ k₂ i₂ = C_P2 p k₂ (Or.inl (Or.inl hk2)) i₂ := by
          dsimp only [C₂]; rw [dite_eq_left (by omega : sepGropeShell OG k₂ % 4 = 2)]; exact hCP2_eq (by omega)
        rw [hE1, hE2]
        exact hP2_EE p k₁ hk1 i₁ k₂ hk2 i₂ hne
      · set p := sepGropeShell OG k₁ / 4
        have hk1 : k₁ ∈ E_even (2 * p) := by change sepGropeShell OG k₁ = 2 * (2 * p); omega
        have hk2 : k₂ ∈ E_even (2 * p) := by change sepGropeShell OG k₂ = 2 * (2 * p); omega
        have hE1 : C₂ k₁ i₁ = C_P1 p k₁ (Or.inl (Or.inl hk1)) i₁ := by
          dsimp only [C₂]; rw [dite_eq_right hm, dite_eq_right (by omega), dite_eq_right (by omega)]
          dsimp only [C₁]; rw [dite_eq_left (by omega : sepGropeShell OG k₁ % 4 = 0)]
        have hE2 : C₂ k₂ i₂ = C_P1 p k₂ (Or.inl (Or.inl hk2)) i₂ := by
          dsimp only [C₂]
          rw [dite_eq_right (by omega : sepGropeShell OG k₂ % 4 ≠ 2), dite_eq_right (by omega), dite_eq_right (by omega)]
          dsimp only [C₁]; rw [dite_eq_left (by omega : sepGropeShell OG k₂ % 4 = 0)]; exact hCP1_eq (by omega)
        rw [hE1, hE2]
        exact hP1_EE p k₁ hk1 i₁ k₂ hk2 i₂ hne
    · exact ((cs_sepEvenBand_disjoint δ_out hq).preimage r).mono
        (((C₂ k₁ i₁).disc.range_core_subset.trans (hC2_even_U h1 i₁)).trans
          (sdiff_subset.trans inter_subset_left))
        (((C₂ k₂ i₂).disc.range_core_subset.trans (hC2_even_U h2 i₂)).trans
          (sdiff_subset.trans inter_subset_left))
  -- All even caps core-disjoint from all odd caps after Pass 2!
  have hC2_EO_core : ∀ k l, sepGropeShell OG k % 2 = 0 → sepGropeShell OG l % 2 = 1 → ∀ i j,
      Disjoint (range (C₂ k i).disc.core) (range (C₂ l j).disc.core) := by
    intro k l hk hl i j
    by_cases hfar : sepGropeShell OG l + 1 < sepGropeShell OG k ∨
        sepGropeShell OG k + 1 < sepGropeShell OG l
    · rcases hfar with hlt | hgt
      · exact ((sepShellBand_disjoint_of_last_lt_first δ_out (by
          unfold sepShellLast sepShellFirst; omega)).preimage r).symm.mono
          ((C₂ k i).disc.range_core_subset.trans (hC2_band k i))
          ((C₂ l j).disc.range_core_subset.trans (hC2_band l j))
      · exact ((sepShellBand_disjoint_of_last_lt_first δ_out (by
          unfold sepShellLast sepShellFirst; omega)).preimage r).mono
          ((C₂ k i).disc.range_core_subset.trans (hC2_band k i))
          ((C₂ l j).disc.range_core_subset.trans (hC2_band l j))
    · by_cases hk2 : sepGropeShell OG k % 4 = 2
      · -- `k = 4p + 2`, `l ∈ {4p + 1, 4p + 3}`: directly separated in Pass-2 batch `p`!
        set p := sepGropeShell OG k / 4
        have hke : k ∈ E_even (2 * p + 1) := by change sepGropeShell OG k = 2 * (2 * p + 1); omega
        have hlne : l ∉ E_even (2 * p + 1) := fun h => by
          change sepGropeShell OG l = 2 * (2 * p + 1) at h; omega
        have hEk : C₂ k i = C_P2 p k (Or.inl (Or.inl hke)) i := by
          dsimp only [C₂]; rw [dite_eq_left hk2]
        rw [hEk]
        by_cases hl1 : sepGropeShell OG l % 4 = 1
        · have hlm : l ∈ L_minus (2 * p + 1) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            change sepGropeShell OG l = 2 * (2 * p + 1) - 1; omega
          have hEl : C₂ l j = C_P2 p l (Or.inl (Or.inr hlm)) j := by
            dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_left hl1]; exact hCP2_eq (by omega)
          rw [hEl]
          exact hP2_EL p k hke i l _ j hlne
        · have hlp : l ∈ L_plus (2 * p + 1) := by
            change sepGropeShell OG l = 2 * (2 * p + 1) + 1; omega
          have hEl : C₂ l j = C_P2 p l (Or.inr hlp) j := by
            dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_right hl1, dite_eq_left (by omega)]
            exact hCP2_eq (by omega)
          rw [hEl]
          exact hP2_EL p k hke i l _ j hlne
      · -- `k = 4p`, `l ∈ {4p - 1, 4p + 1}`: separated in Pass-1 batch `p`, and Pass 2 moves `l` only in `U_even (2p ± 1)` disjoint from `U_even (2p)`!
        set p := sepGropeShell OG k / 4
        have hke : k ∈ E_even (2 * p) := by change sepGropeShell OG k = 2 * (2 * p); omega
        have hlne : l ∉ E_even (2 * p) := fun h => by
          change sepGropeShell OG l = 2 * (2 * p) at h; omega
        rw [Set.disjoint_left]
        rintro x hxk ⟨u, rfl⟩
        have hxkU : (C₂ l j).disc.core u ∈ U_even (2 * p) := by
          have := hC2_even_U hk i ((C₂ k i).disc.range_core_subset hxk)
          rwa [show sepGropeShell OG k / 2 = 2 * p by omega] at this
        have hEq_C1 : (C₂ l j).disc.core u = (C₁ l j).disc.core u := by
          change (C₂ l j).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = (C₁ l j).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hxkU' : (C₂ l j).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_even (2 * p) := hxkU
          dsimp only [C₂] at hxkU' ⊢
          rw [dite_eq_right (by omega : sepGropeShell OG l % 4 ≠ 2)] at hxkU' ⊢
          by_contra hne_u
          by_cases hl1 : sepGropeShell OG l % 4 = 1
          · rw [dite_eq_left hl1] at hne_u hxkU'
            have hIn := hP2_mod (sepGropeShell OG l / 4) l _ j (u, ⟨0, mem_closedBall_self zero_le_one⟩) (by
              intro hE; change sepGropeShell OG l = 2 * (2 * (sepGropeShell OG l / 4) + 1) at hE; omega) hne_u
            exact Set.disjoint_left.mp (cs_sepEvenBand_disjoint δ_out
              (by omega : 2 * p ≠ 2 * (sepGropeShell OG l / 4) + 1)) hxkU'.1.1 hIn.1.1
          · rw [dite_eq_right hl1, dite_eq_left (by omega : sepGropeShell OG l % 4 = 3)] at hne_u hxkU'
            have hIn := hP2_mod (sepGropeShell OG l / 4) l _ j (u, ⟨0, mem_closedBall_self zero_le_one⟩) (by
              intro hE; change sepGropeShell OG l = 2 * (2 * (sepGropeShell OG l / 4) + 1) at hE; omega) hne_u
            exact Set.disjoint_left.mp (cs_sepEvenBand_disjoint δ_out
              (by omega : 2 * p ≠ 2 * (sepGropeShell OG l / 4) + 1)) hxkU'.1.1 hIn.1.1
        have hC2k_eq : C₂ k i = C_P1 p k (Or.inl (Or.inl hke)) i := by
          dsimp only [C₂]
          rw [dite_eq_right hk2, dite_eq_right (by omega), dite_eq_right (by omega)]
          dsimp only [C₁]; rw [dite_eq_left (by omega : sepGropeShell OG k % 4 = 0)]
        rw [hC2k_eq, hEq_C1] at hxk
        by_cases hl1 : sepGropeShell OG l % 4 = 1
        · have hlp : l ∈ L_plus (2 * p) := by change sepGropeShell OG l = 2 * (2 * p) + 1; omega
          have hC1l_eq : C₁ l j = C_P1 p l (Or.inr hlp) j := by
            dsimp only [C₁]; rw [dite_eq_right (by omega), dite_eq_left hl1]
            exact hCP1_eq (by omega)
          exact Set.disjoint_left.mp (hP1_EL p k hke i l _ j hlne) hxk ⟨u, congrArg (fun c => c.disc.core u) hC1l_eq.symm⟩
        · have hlm : l ∈ L_minus (2 * p) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            change sepGropeShell OG l = 2 * (2 * p) - 1; omega
          have hC1l_eq : C₁ l j = C_P1 p l (Or.inl (Or.inr hlm)) j := by
            dsimp only [C₁]; rw [dite_eq_right (by omega), dite_eq_right hl1, dite_eq_left (by omega)]
            exact hCP1_eq (by omega)
          exact Set.disjoint_left.mp (hP1_EL p k hke i l _ j hlne) hxk ⟨u, congrArg (fun c => c.disc.core u) hC1l_eq.symm⟩
  -- Distinct odd shells remain pairwise core-disjoint after Pass 2!
  have hC2_odd_disj : ∀ k₁ k₂, sepGropeShell OG k₁ % 2 = 1 → sepGropeShell OG k₂ % 2 = 1 →
      sepGropeShell OG k₁ ≠ sepGropeShell OG k₂ → ∀ i₁ i₂,
      Disjoint (range (C₂ k₁ i₁).disc.core) (range (C₂ k₂ i₂).disc.core) := by
    have hAux : ∀ {a b : OG.κ}, sepGropeShell OG a % 2 = 1 → sepGropeShell OG b % 2 = 1 →
        sepGropeShell OG a < sepGropeShell OG b → ∀ ia ib,
        Disjoint (range (C₂ a ia).disc.core) (range (C₂ b ib).disc.core) := by
      intro a b ha hb hlt ia ib
      by_cases hfar : sepGropeShell OG a + 2 < sepGropeShell OG b
      · exact ((sepShellBand_disjoint_of_last_lt_first δ_out (by
          unfold sepShellLast sepShellFirst; omega)).preimage r).mono
          ((C₂ a ia).disc.range_core_subset.trans (hC2_band a ia))
          ((C₂ b ib).disc.range_core_subset.trans (hC2_band b ib))
      · have hstep : sepGropeShell OG b = sepGropeShell OG a + 2 := by omega
        by_cases ha1 : sepGropeShell OG a % 4 = 1
        · -- `a = 4p + 1`, `b = 4p + 3`: SAME Pass-2 batch `p`!
          set p := sepGropeShell OG a / 4
          have hlm : a ∈ L_minus (2 * p + 1) := by
            dsimp only [L_minus]; rw [ite_eq_right (by omega)]
            change sepGropeShell OG a = 2 * (2 * p + 1) - 1; omega
          have hlp : b ∈ L_plus (2 * p + 1) := by
            change sepGropeShell OG b = 2 * (2 * p + 1) + 1; omega
          have hEa : C₂ a ia = C_P2 p a (Or.inl (Or.inr hlm)) ia := by
            dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_left ha1]
          have hEb : C₂ b ib = C_P2 p b (Or.inr hlp) ib := by
            dsimp only [C₂]; rw [dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by omega : sepGropeShell OG b % 4 = 3)]; exact hCP2_eq (by omega)
          rw [hEa, hEb]
          exact hP2_LL p a hlm b hlp ia ib
        · -- `a = 4p + 3`, `b = 4(p+1) + 1`: `C₁ a ∪ U_even (2p+1)` vs `C₁ b ∪ U_even (2p+3)`!
          set p := sepGropeShell OG a / 4
          have hap : sepGropeShell OG a = 4 * p + 3 := by omega
          have hbp : sepGropeShell OG b = 4 * (p + 1) + 1 := by omega
          rw [Set.disjoint_left]
          rintro x ⟨ua, hua⟩ ⟨ub, hub⟩
          have hma := hC2_odd_rng ha ia ((C₂ a ia).disc.range_core_subset ⟨ua, hua⟩)
          have hmb := hC2_odd_rng hb ib ((C₂ b ib).disc.range_core_subset ⟨ub, hub⟩)
          rw [show sepGropeShell OG a / 4 = p by omega] at hma
          rw [show sepGropeShell OG b / 4 = p + 1 by omega] at hmb
          have ha_c1 : (C₂ a ia).disc.core ua = (C₁ a ia).disc.core ua ∨ x ∈ U_even (2 * p + 1) := by
            by_cases he : (C₂ a ia).disc.framing (ua, ⟨0, mem_closedBall_self zero_le_one⟩) = (C₁ a ia).disc.framing (ua, ⟨0, mem_closedBall_self zero_le_one⟩)
            · exact Or.inl he
            · right; rw [← hua]; dsimp only [C₂] at he ⊢
              rw [dite_eq_right (by omega), dite_eq_right ha1, dite_eq_left (by omega)] at he ⊢
              have hm := hP2_mod (sepGropeShell OG a / 4) a _ ia (ua, ⟨0, mem_closedBall_self zero_le_one⟩) (by
                intro hE; change sepGropeShell OG a = 2 * (2 * (sepGropeShell OG a / 4) + 1) at hE; omega) he
              exact (congrArg (fun t => U_even (2 * t + 1)) (show sepGropeShell OG a / 4 = p by omega)).subset hm
          have hb_c1 : (C₂ b ib).disc.core ub = (C₁ b ib).disc.core ub ∨ x ∈ U_even (2 * (p + 1) + 1) := by
            by_cases he : (C₂ b ib).disc.framing (ub, ⟨0, mem_closedBall_self zero_le_one⟩) = (C₁ b ib).disc.framing (ub, ⟨0, mem_closedBall_self zero_le_one⟩)
            · exact Or.inl he
            · right; rw [← hub]; dsimp only [C₂] at he ⊢
              rw [dite_eq_right (by omega), dite_eq_left (by omega)] at he ⊢
              have hm := hP2_mod (sepGropeShell OG b / 4) b _ ib (ub, ⟨0, mem_closedBall_self zero_le_one⟩) (by
                intro hE; change sepGropeShell OG b = 2 * (2 * (sepGropeShell OG b / 4) + 1) at hE; omega) he
              exact (congrArg (fun t => U_even (2 * t + 1)) (show sepGropeShell OG b / 4 = p + 1 by omega)).subset hm
          rcases ha_c1 with hea | hUa
          · rcases hb_c1 with heb | hUb
            · exact Set.disjoint_left.mp (hC1_odd_disj ha hb (by omega) ia ib)
                ⟨ua, hea.symm.trans hua⟩ ⟨ub, heb.symm.trans hub⟩
            · have hxA := hC1_odd_band ha ia ((C₁ a ia).disc.range_core_subset ⟨ua, hea.symm.trans hua⟩)
              have hDj := sepShellBand_disjoint_of_last_lt_first δ_out
                (m := 4 * p + 3) (n := 2 * (2 * (p + 1) + 1)) (by unfold sepShellLast sepShellFirst; omega)
              exact Set.disjoint_left.mp hDj
                (show r x ∈ sepShellBand δ_out (4 * p + 3) by rw [← hap]; exact hxA)
                (show r x ∈ sepShellBand δ_out (2 * (2 * (p + 1) + 1)) by rw [cs_sepShellBand_even_eq]; exact hUb.1.1)
          · rcases hb_c1 with heb | hUb
            · have hxB := hC1_odd_band hb ib ((C₁ b ib).disc.range_core_subset ⟨ub, heb.symm.trans hub⟩)
              have hDj := sepShellBand_disjoint_of_last_lt_first δ_out
                (m := 2 * (2 * p + 1)) (n := 4 * (p + 1) + 1) (by unfold sepShellLast sepShellFirst; omega)
              exact Set.disjoint_left.mp hDj
                (show r x ∈ sepShellBand δ_out (2 * (2 * p + 1)) by rw [cs_sepShellBand_even_eq]; exact hUa.1.1)
                (show r x ∈ sepShellBand δ_out (4 * (p + 1) + 1) by rw [← hbp]; exact hxB)
            · exact Set.disjoint_left.mp (cs_sepEvenBand_disjoint δ_out
                (by omega : 2 * p + 1 ≠ 2 * (p + 1) + 1)) hUa.1.1 hUb.1.1
    intro k₁ k₂ h1 h2 hne i₁ i₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hAux h1 h2 hlt i₁ i₂
    · exact (hAux h2 h1 hgt i₂ i₁).symm
  -- Step 3: Cross-parity + mod-4 odd frame thinning (`PartitionThin4D`)!
  obtain ⟨C₃, hC3_EO, hC3_lf, hC3_sub, hC3_open, hC3_coreMap, hC3_core, _⟩ :=
    sepV3_thinEvenOdd_of_coreClear hBody_pw C₂
      (cs_locallyFinite_capFamily hNsep_lf C₂ hC2_enlarged) hC2_open hC2_EO_core
  let Z₀ : Set M := ⋃ k : {k // sepGropeShell OG k % 2 = 0},
    ⋃ i : Height2CapIndex (G_W k.1), range (C₃ k.1 i).disc.framing
  have hZ₀_closed : IsClosed Z₀ :=
    sepEvenOutput_isClosed (sepEnlargedNhd OG N₀ G_W) hNsep_lf (fun k i => C₃ k.1 i)
      (fun k i => (hC3_sub k.1 i).trans (hC2_enlarged k.1 i))
  -- Mod-4 thinning on odd caps (`(shell / 2) % 2 = 0` vs `1`)!
  let J_odd := Σ k : {k // sepGropeShell OG k % 2 = 1}, Height2CapIndex (G_W k.1)
  have hJodd_inj : Function.Injective (fun j : J_odd => (⟨j.1.1, j.2⟩ : Σ k, Height2CapIndex (G_W k))) := by
    rintro ⟨⟨k₁, _⟩, i₁⟩ ⟨⟨k₂, _⟩, i₂⟩ h; cases h; rfl
  obtain ⟨C₄_odd, hC4_pw_mod, _hC4_lf, hC4_sub, hC4_open, hC4_coreMap, hC4_core, _⟩ :=
    sepFamily_thinAcrossPartition (fun j : J_odd => height2CapBoundary (G_W j.1.1) j.2)
      (fun j : J_odd => C₃ j.1.1 j.2) (hC3_lf.comp_injective hJodd_inj)
      {j : J_odd | (sepGropeShell OG j.1.1 / 2) % 2 = 0}
      (fun j₁ hj₁ j₂ hj₂ => by
        have hneS : sepGropeShell OG j₁.1.1 ≠ sepGropeShell OG j₂.1.1 := fun h => by
          change (sepGropeShell OG j₁.1.1 / 2) % 2 = 0 at hj₁
          change ¬ (sepGropeShell OG j₂.1.1 / 2) % 2 = 0 at hj₂
          omega
        have hneK : j₁.1.1 ≠ j₂.1.1 := fun h => hneS (congrArg _ h)
        have hcb : ∀ (a b : J_odd), a.1.1 ≠ b.1.1 →
            Disjoint (range (C₃ a.1.1 a.2).disc.core) (range (height2CapBoundary (G_W b.1.1) b.2).map) :=
          fun a b hab => (cs_cap_range_disjoint_foreign_body hBody_pw (C₃ a.1.1 a.2)
            (fun m => (hC2_open a.1.1 a.2 m).mono_left (hC3_open a.1.1 a.2)) hab).mono
              (C₃ a.1.1 a.2).disc.range_core_subset (height2CapBoundary_subset_body (G_W b.1.1) b.2)
        have hcoreD : Disjoint (range (C₃ j₁.1.1 j₁.2).disc.core) (range (C₃ j₂.1.1 j₂.2).disc.core) := by
          rw [show range (C₃ j₁.1.1 j₁.2).disc.core = range (C₂ j₁.1.1 j₁.2).disc.core from
              congrArg range (funext (hC3_core j₁.1.1 j₁.2)),
            show range (C₃ j₂.1.1 j₂.2).disc.core = range (C₂ j₂.1.1 j₂.2).disc.core from
              congrArg range (funext (hC3_core j₂.1.1 j₂.2))]
          exact hC2_odd_disj j₁.1.1 j₂.1.1 j₁.1.2 j₂.1.2 hneS j₁.2 j₂.2
        exact (Disjoint.union_right hcoreD (hcb j₁ j₂ hneK)).union_left
          (Disjoint.union_right (hcb j₂ j₁ hneK.symm).symm
            ((hBody_pw hneK).mono (height2CapBoundary_subset_body _ _) (height2CapBoundary_subset_body _ _))))
  -- Pairwise-disjoint full-clear odd open rooms `V_odd q`!
  let E_odd (q : ℕ) : Set OG.κ := {k | sepGropeShell OG k = 2 * q + 1}
  let A_item (k : OG.κ) : Set M :=
    if ho : sepGropeShell OG k % 2 = 1 then
      crossShellExtCoreBody (G_W k) ∪ ⋃ i, range (C₄_odd ⟨⟨k, ho⟩, i⟩).disc.framing
    else ∅
  have hAitem_cpt (k : OG.κ) : IsCompact (A_item k) := by
    dsimp only [A_item]; split_ifs with ho
    · exact (isCompact_crossShellExtCoreBody (G_W k)).union
        (isCompact_iUnion fun i => isCompact_range (C₄_odd ⟨⟨k, ho⟩, i⟩).disc.framing.continuous)
    · exact isCompact_empty
  have hAitem_enlarged (k : OG.κ) : A_item k ⊆ sepEnlargedNhd OG N₀ G_W k := by
    dsimp only [A_item]; split_ifs with ho
    · exact union_subset
        (((crossShellExtCoreBody_subset_bodyCarrier (G_W k)).trans
          ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub k))).trans subset_union_left)
        (iUnion_subset fun i => (hC4_sub ⟨⟨k, ho⟩, i⟩).trans ((hC3_sub k i).trans (hC2_enlarged k i)))
    · exact empty_subset _
  obtain ⟨hAodd_cpt, hAodd_lf⟩ :=
    sepOddCarrier_compact_lf hGW_sub hNlf A_item hAitem_cpt (hNsep_lf.subset hAitem_enlarged)
  have hAodd_pw : Pairwise (fun q q' => Disjoint (sepOddCarrier OG A_item q) (sepOddCarrier OG A_item q')) := by
    intro q q' hqq'
    rw [Set.disjoint_left]; intro x hx1 hx2
    rcases mem_iUnion.mp hx1 with ⟨⟨k₁, hk1⟩, hxk1⟩
    rcases mem_iUnion.mp hx2 with ⟨⟨k₂, hk2⟩, hxk2⟩
    change sepGropeShell OG k₁ = 2 * q + 1 at hk1
    change sepGropeShell OG k₂ = 2 * q' + 1 at hk2
    have ho1 : sepGropeShell OG k₁ % 2 = 1 := by omega
    have ho2 : sepGropeShell OG k₂ % 2 = 1 := by omega
    have hneK : k₁ ≠ k₂ := fun h => by rw [h] at hk1; omega
    dsimp only [A_item] at hxk1 hxk2
    rw [dite_eq_left ho1] at hxk1; rw [dite_eq_left ho2] at hxk2
    rcases hxk1 with hB1 | hF1
    · rcases hxk2 with hB2 | hF2
      · exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw hneK)
          hB1 (crossShellExtCoreBody_subset_bodyCarrier (G_W k₂) hB2)
      · rcases mem_iUnion.mp hF2 with ⟨i₂, hi2⟩
        exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody_pw (C₂ k₂ i₂)
          (hC2_open k₂ i₂) hneK.symm) ((hC3_sub k₂ i₂) (hC4_sub ⟨⟨k₂, ho2⟩, i₂⟩ hi2))
            (crossShellExtCoreBody_subset_bodyCarrier (G_W k₁) hB1)
    · rcases mem_iUnion.mp hF1 with ⟨i₁, hi1⟩
      rcases hxk2 with hB2 | hF2
      · exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody_pw (C₂ k₁ i₁)
          (hC2_open k₁ i₁) hneK) ((hC3_sub k₁ i₁) (hC4_sub ⟨⟨k₁, ho1⟩, i₁⟩ hi1))
            (crossShellExtCoreBody_subset_bodyCarrier (G_W k₂) hB2)
      · rcases mem_iUnion.mp hF2 with ⟨i₂, hi2⟩
        by_cases hpar : q % 2 = q' % 2
        · have hfar : q + 1 < q' ∨ q' + 1 < q := by omega
          have hxB1 := hC2_band k₁ i₁ (hC3_sub k₁ i₁ (hC4_sub ⟨⟨k₁, ho1⟩, i₁⟩ hi1))
          have hxB2 := hC2_band k₂ i₂ (hC3_sub k₂ i₂ (hC4_sub ⟨⟨k₂, ho2⟩, i₂⟩ hi2))
          rcases hfar with hlt | hgt
          · exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out (by
              unfold sepShellLast sepShellFirst; omega)) hxB1 hxB2
          · exact Set.disjoint_left.mp (sepShellBand_disjoint_of_last_lt_first δ_out (by
              unfold sepShellLast sepShellFirst; omega)) hxB2 hxB1
        · by_cases hq0 : q % 2 = 0
          · exact Set.disjoint_left.mp (hC4_pw_mod ⟨⟨k₁, ho1⟩, i₁⟩ (by change (sepGropeShell OG k₁ / 2) % 2 = 0; omega)
              ⟨⟨k₂, ho2⟩, i₂⟩ (by change ¬ (sepGropeShell OG k₂ / 2) % 2 = 0; omega)) hi1 hi2
          · exact Set.disjoint_left.mp (hC4_pw_mod ⟨⟨k₂, ho2⟩, i₂⟩ (by change (sepGropeShell OG k₂ / 2) % 2 = 0; omega)
              ⟨⟨k₁, ho1⟩, i₁⟩ (by change ¬ (sepGropeShell OG k₁ / 2) % 2 = 0; omega)) hi2 hi1
  let U_odd (q : ℕ) : Set M :=
    (r ⁻¹' sepOddBand δ_out q ∩ OG.obstacleWExtᶜ) \ ((ForeignBodies (E_odd q) ∪ AllDuals) ∪ Z₀)
  have hUodd_open (q : ℕ) : IsOpen (U_odd q) :=
    (((isOpen_sepOddBand δ_out q).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff
        (((hForeign_closed (E_odd q)).union hAllDuals_closed).union hZ₀_closed)
  have hAodd_U (q : ℕ) : sepOddCarrier OG A_item q ⊆ U_odd q := by
    intro x hx; rcases mem_iUnion.mp hx with ⟨⟨k, hk⟩, hxk⟩
    have ho : sepGropeShell OG k % 2 = 1 := by change sepGropeShell OG k = 2 * q + 1 at hk; omega
    dsimp only [A_item] at hxk; rw [dite_eq_left ho] at hxk
    rcases hxk with hB | hF
    · have hband : x ∈ r ⁻¹' sepOddBand δ_out q := by
        have hb := hN₀_band k (hGW_sub k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
          (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hB)))
        change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
        rwa [show sepGropeShell OG k = 2 * q + 1 from hk, cs_sepShellBand_odd_eq] at hb
      refine ⟨⟨hband, Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_obstacleWExt
        hN₀_disj hN₀_outer hN₀_other hGW_sub k) hB⟩, ?_⟩
      rintro ((hFor | hD) | hZ)
      · rcases mem_iUnion.mp hFor with ⟨⟨l, hl⟩, hxl⟩
        exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_foreign_body hBody_pw
          (fun h => hl (by subst h; exact hk))) hB hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (crossShellExtCoreBody_disjoint_dual Q k l) hB hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hle⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨i, hxi⟩
        exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody_pw (C₂ l i)
          (hC2_open l i) (fun h => by rw [h] at hle; omega)) (hC3_sub l i hxi)
            (crossShellExtCoreBody_subset_bodyCarrier (G_W k) hB)
    · rcases mem_iUnion.mp hF with ⟨i, hxi⟩
      have hxi3 := hC4_sub ⟨⟨k, ho⟩, i⟩ hxi
      have hxi2 := hC3_sub k i hxi3
      have hband : x ∈ r ⁻¹' sepOddBand δ_out q := by
        have hb := hC2_band k i hxi2
        change r x ∈ sepShellBand δ_out (sepGropeShell OG k) at hb
        rwa [show sepGropeShell OG k = 2 * q + 1 from hk, cs_sepShellBand_odd_eq] at hb
      refine ⟨⟨hband, hC2_ext k i hxi2⟩, ?_⟩
      rintro ((hFor | hD) | hZ)
      · rcases mem_iUnion.mp hFor with ⟨⟨l, hl⟩, hxl⟩
        exact Set.disjoint_left.mp (cs_cap_range_disjoint_foreign_body hBody_pw (C₂ k i)
          (hC2_open k i) (fun h => hl (by subst h; exact hk))) hxi2 hxl
      · rcases mem_iUnion.mp hD with ⟨l, hxl⟩
        exact Set.disjoint_left.mp (hC2_dual k i l) hxi2 hxl
      · rcases mem_iUnion.mp hZ with ⟨⟨l, hle⟩, hxl⟩
        rcases mem_iUnion.mp hxl with ⟨j, hxj⟩
        exact Set.disjoint_left.mp (hC3_EO l k hle ho j i) hxj hxi3
  obtain ⟨V_odd, hVodd_open, hA_V, hV_U, hV_pw⟩ :=
    sepLocallyFinite_disjointOpen (sepOddCarrier OG A_item) U_odd
      hAodd_cpt hAodd_lf hAodd_pw hUodd_open hAodd_U
  -- Pass 3 (Round 1): All odd shells `2 * q + 1` separated in parallel inside `V_odd q`!
  have hP3_ex : ∀ q : ℕ,
      ∃ C_O : ∀ k, k ∈ E_odd q ∪ ∅ ∪ ∅ → ∀ i, SmoothCap4D (height2CapBoundary (G_W k) i),
        (∀ k (hk : k ∈ E_odd q) i, range (C_O k (Or.inl (Or.inl hk)) i).disc.framing ⊆ V_odd q) ∧
        (∀ k hk i l, Disjoint ((C_O k hk i).disc.framing '' {p₀ | (p₀.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ k hk i l, Disjoint (range (C_O k hk i).disc.framing) (range (Q.dual l).framing)) ∧
        (∀ k₁ hk₁ i₁ k₂ hk₂ i₂, (⟨k₁, i₁⟩ : Σ k, Height2CapIndex (G_W k)) ≠ ⟨k₂, i₂⟩ →
          Disjoint (range (C_O k₁ (Or.inl (Or.inl hk₁)) i₁).disc.core)
            (range (C_O k₂ (Or.inl (Or.inl hk₂)) i₂).disc.core)) ∧
        (∀ k hk i x y, x ≠ y → (C_O k hk i).disc.core x = (C_O k hk i).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (C_O k hk i).disc)
            (discCoreMap4D (C_O k hk i).disc) x.1 y.1 ≠ 0) ∧
        (∀ k hk i, {q₀ : ClosedD2 × ClosedD2 | q₀.1 ≠ q₀.2 ∧
          (C_O k hk i).disc.core q₀.1 = (C_O k hk i).disc.core q₀.2}.Finite) ∧
        (∀ k hk i x y z, x ≠ y → x ≠ z → y ≠ z →
          (C_O k hk i).disc.core x = (C_O k hk i).disc.core y →
          (C_O k hk i).disc.core x ≠ (C_O k hk i).disc.core z) ∧
        (∀ k hk i, discSelfInterSignSum P.orient (C_O k hk i).disc = 0) := by
    intro q
    have hmem_odd : ∀ k, k ∈ E_odd q ∪ ∅ ∪ ∅ → sepGropeShell OG k % 2 = 1 := fun k hk => by
      rcases hk with (hk | hk) | hk
      · change sepGropeShell OG k = 2 * q + 1 at hk; omega
      · exact hk.elim
      · exact hk.elim
    obtain ⟨C_O, h1, _, _, h4, h5, h6, _, _, h9, h10, h11, h12⟩ :=
      hBatch (E_odd q) ∅ ∅ (sepGropeShell_fiber_finite hGW_sub hNlf (2 * q + 1))
        finite_empty finite_empty (disjoint_empty _) (disjoint_empty _) (disjoint_empty _)
        (V_odd q) (hVodd_open q)
        (Set.disjoint_left.mpr fun _ hx hobs => (hV_U q hx).1.2 hobs)
        (fun l => Set.disjoint_left.mpr fun _ hx hd =>
          (hV_U q hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hd⟩))))
        (fun l hl => Set.disjoint_left.mpr fun _ hx hb =>
          (hV_U q hx).2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hl⟩, hb⟩))))
        (fun k hk x hx => hA_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, by
          dsimp only [A_item]; rw [dite_eq_left (by change sepGropeShell OG k = 2 * q + 1 at hk; omega)]
          exact Or.inl hx⟩))
        (fun k hk i => C₄_odd ⟨⟨k, hmem_odd k hk⟩, i⟩)
        (fun k hk i x hx => hA_V q (mem_iUnion.mpr ⟨⟨k, hk⟩, by
          dsimp only [A_item]; rw [dite_eq_left (by change sepGropeShell OG k = 2 * q + 1 at hk; omega)]
          exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)⟩))
        (fun k hk i l => (hC2_open k i l).mono_left ((hC4_open ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC3_open k i)))
        (fun k hk i l => (hC2_dual k i l).mono_left ((hC4_sub ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC3_sub k i)))
        (fun k hk i x y hxy hEq => by
          rw [(hC4_coreMap ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC3_coreMap k i)]
          rw [hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ x, hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ y,
            hC3_core k i x, hC3_core k i y] at hEq
          exact hC2_sign k i x y hxy hEq)
        (fun k hk i => (hC2_fin k i).subset fun ⟨x, y⟩ ⟨hxy, hEq⟩ => ⟨hxy, by
          rwa [hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ x, hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ y,
            hC3_core k i x, hC3_core k i y] at hEq⟩)
        (fun k hk i x y z hxy hxz hyz hEq => by
          rw [hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ x, hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ y,
            hC3_core k i x, hC3_core k i y] at hEq
          rw [hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ x, hC4_core ⟨⟨k, hmem_odd k hk⟩, i⟩ z,
            hC3_core k i x, hC3_core k i z]
          exact hC2_nt k i x y z hxy hxz hyz hEq)
        (fun k hk i => (cs_coreMap_balance_eq P.orient
          ((hC4_coreMap ⟨⟨k, hmem_odd k hk⟩, i⟩).trans (hC3_coreMap k i))).trans (hC2_bal k i))
        (fun _ hk₁ => hk₁.elim)
    exact ⟨C_O, h1, h4, h5, h6, h9, h10, h11, h12⟩
  choose C_O hO_sub hO_open hO_dual hO_EE hO_sign hO_fin hO_nt hO_bal using hP3_ex
  -- Final assembly into `V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)`!
  let C_final : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h0 : sepGropeShell OG k % 2 = 0 then C₃ k i
      else C_O (sepGropeShell OG k / 2) k
        (Or.inl (Or.inl (show sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 by omega))) i
  apply sepBalancedCaps_of_local_surgery Q hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other
    hBody_pw hInner_GW hNlf C_final
  · intro k i x hx; dsimp only [C_final] at hx; split_ifs at hx with h0
    · exact hC2_band k i (hC3_sub k i (image_subset_range _ _ hx))
    · change r x ∈ sepShellBand δ_out (sepGropeShell OG k)
      have hqo : sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 := by omega
      rw [hqo, cs_sepShellBand_odd_eq]
      exact (hV_U _ (hO_sub (sepGropeShell OG k / 2) k hqo i (image_subset_range _ _ hx))).1.1
  · intro k i x hx; dsimp only [C_final] at hx; split_ifs at hx with h0
    · exact hC2_ext k i (hC3_sub k i (image_subset_range _ _ hx))
    · have hqo : sepGropeShell OG k = 2 * (sepGropeShell OG k / 2) + 1 := by omega
      exact (hV_U _ (hO_sub (sepGropeShell OG k / 2) k hqo i (image_subset_range _ _ hx))).1.2
  · intro k i l; dsimp only [C_final]; split_ifs with h0
    · exact (hC2_open k i l).mono_left (hC3_open k i)
    · exact hO_open _ _ _ _ _
  · intro k i l; dsimp only [C_final]; split_ifs with h0
    · exact (hC2_dual k i l).mono_left ((image_subset_range _ _).trans (hC3_sub k i))
    · exact (hO_dual _ _ _ _ _).mono_left (image_subset_range _ _)
  · rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne _ _
    dsimp only [C_final]
    by_cases h1 : sepGropeShell OG k₁ % 2 = 0 <;> by_cases h2 : sepGropeShell OG k₂ % 2 = 0
    · rw [dite_eq_left h1, dite_eq_left h2]
      rw [show range (C₃ k₁ i₁).disc.core = range (C₂ k₁ i₁).disc.core from
          congrArg range (funext (hC3_core k₁ i₁)),
        show range (C₃ k₂ i₂).disc.core = range (C₂ k₂ i₂).disc.core from
          congrArg range (funext (hC3_core k₂ i₂))]
      exact hC2_even_pair k₁ k₂ h1 h2 i₁ i₂ hne
    · rw [dite_eq_left h1, dite_eq_right h2]
      have hq2 : sepGropeShell OG k₂ = 2 * (sepGropeShell OG k₂ / 2) + 1 := by omega
      exact Set.disjoint_left.mpr fun x hx1 hx2 =>
        (hV_U _ (hO_sub (sepGropeShell OG k₂ / 2) k₂ hq2 i₂
          ((C_O (sepGropeShell OG k₂ / 2) k₂ (Or.inl (Or.inl hq2)) i₂).disc.range_core_subset hx2))).2
          (Or.inr (mem_iUnion.mpr ⟨⟨k₁, h1⟩, mem_iUnion.mpr ⟨i₁, (C₃ k₁ i₁).disc.range_core_subset hx1⟩⟩))
    · rw [dite_eq_right h1, dite_eq_left h2]
      have hq1 : sepGropeShell OG k₁ = 2 * (sepGropeShell OG k₁ / 2) + 1 := by omega
      exact Set.disjoint_left.mpr fun x hx1 hx2 =>
        (hV_U _ (hO_sub (sepGropeShell OG k₁ / 2) k₁ hq1 i₁
          ((C_O (sepGropeShell OG k₁ / 2) k₁ (Or.inl (Or.inl hq1)) i₁).disc.range_core_subset hx1))).2
          (Or.inr (mem_iUnion.mpr ⟨⟨k₂, h2⟩, mem_iUnion.mpr ⟨i₂, (C₃ k₂ i₂).disc.range_core_subset hx2⟩⟩))
    · rw [dite_eq_right h1, dite_eq_right h2]
      by_cases hq : sepGropeShell OG k₁ / 2 = sepGropeShell OG k₂ / 2
      · obtain ⟨q, hq1, hq2⟩ : ∃ q, sepGropeShell OG k₁ = 2 * q + 1 ∧ sepGropeShell OG k₂ = 2 * q + 1 :=
          ⟨sepGropeShell OG k₁ / 2, by omega, by omega⟩
        have hCO_eq : ∀ {a b : ℕ} {k : OG.κ} {ha hb} {i : Height2CapIndex (G_W k)},
            a = b → C_O a k ha i = C_O b k hb i := by rintro a b k ha hb i rfl; rfl
        have hE1 : C_O (sepGropeShell OG k₁ / 2) k₁
            (Or.inl (Or.inl (show sepGropeShell OG k₁ = 2 * (sepGropeShell OG k₁ / 2) + 1 by omega))) i₁ =
            C_O q k₁ (Or.inl (Or.inl hq1)) i₁ := hCO_eq (by omega)
        have hE2 : C_O (sepGropeShell OG k₂ / 2) k₂
            (Or.inl (Or.inl (show sepGropeShell OG k₂ = 2 * (sepGropeShell OG k₂ / 2) + 1 by omega))) i₂ =
            C_O q k₂ (Or.inl (Or.inl hq2)) i₂ := hCO_eq (by omega)
        rw [hE1, hE2]
        exact hO_EE q k₁ hq1 i₁ k₂ hq2 i₂ hne
      · have hq1 : sepGropeShell OG k₁ = 2 * (sepGropeShell OG k₁ / 2) + 1 := by omega
        have hq2 : sepGropeShell OG k₂ = 2 * (sepGropeShell OG k₂ / 2) + 1 := by omega
        exact (hV_pw hq).mono
          ((C_O (sepGropeShell OG k₁ / 2) k₁ (Or.inl (Or.inl hq1)) i₁).disc.range_core_subset.trans
            (hO_sub (sepGropeShell OG k₁ / 2) k₁ hq1 i₁))
          ((C_O (sepGropeShell OG k₂ / 2) k₂ (Or.inl (Or.inl hq2)) i₂).disc.range_core_subset.trans
            (hO_sub (sepGropeShell OG k₂ / 2) k₂ hq2 i₂))
  · intro k i u v huv hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hC3_coreMap k i]; rw [hC3_core k i u, hC3_core k i v] at hEq; exact hC2_sign k i u v huv hEq
    · exact hO_sign _ _ _ _ u v huv hEq
  · intro k i; dsimp only [C_final]; split_ifs with h0
    · simpa only [hC3_core] using hC2_fin k i
    · exact hO_fin _ _ _ _
  · intro k i x y z hxy hxz hyz hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h0
    · rw [hC3_core k i x, hC3_core k i y] at hEq; rw [hC3_core k i x, hC3_core k i z]
      exact hC2_nt k i x y z hxy hxz hyz hEq
    · exact hO_nt _ _ _ _ x y z hxy hxz hyz hEq
  · intro k i; dsimp only [C_final]; split_ifs with h0
    · exact (cs_coreMap_balance_eq P.orient (hC3_coreMap k i)).trans (hC2_bal k i)
    · exact hO_bal _ _ _ _

/-- **Full-Frame Upgraded Global Output**: combines `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope`
with `V3BalancedCoreCaps_v2.exists_separatedFrames` and exposes pairwise-disjoint locally finite
full cap frames inside `N_sep := sepEnlargedNhd OG N₀ G_W`. -/
theorem swarm_crossShell_v3BalancedCoreCaps_v2_separatedFrames
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (hBatch : CrossShellThreePassBalancedSepHyp Q) :
    ∃ (N_sep : OG.κ → Set M) (E : V3BalancedCoreCaps_v2 Q N_sep),
      Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)) ∧
      LocallyFinite (fun j : Σ k, Height2CapIndex (G_W k) => range (E.cap j.1 j.2).disc.framing) := by
  obtain ⟨V⟩ := swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope Q hN₀_disj hN₀_small hGW_sub
    hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B hBatch
  obtain ⟨E, hPw, hLF, _⟩ := V.exists_separatedFrames
  exact ⟨sepEnlargedNhd OG N₀ G_W, E, hPw, hLF⟩

end ThreePassGlobalEngine

/-! ## Part 5 — Exact `P1BHeight2CoreCapSeparationV3_v2` Top-Level Exports -/

section P1BExports

/-- Exact top-level Frontier #4 reduction from single-grope balanced caps + three-pass local
balanced cross-index separation. -/
theorem swarm_crossShell_p1b_sep_v2_of_singleGrope
    (hSingle : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
      (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hNlf : LocallyFinite N₀)
      (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
      (_Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
      (Ncopy : OG.κ → Set M)
      (_hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k)
      (_hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)),
      ∀ k, Nonempty (SwarmSepSingleGropeBalancedCaps Q k))
    (hBatch : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      CrossShellThreePassBalancedSepHyp Q) :
    P1BHeight2CoreCapSeparationV3_v2 := by
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw _hCapBody hInner_GW Q hNlf Cgen Ctf Ncopy hNcopy_sub
    hNcopy_foreign hFactory
  let B k := Classical.choice (hSingle OG N₀ G_W Q hN₀_disj hN₀_small hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hNlf Cgen Ctf Ncopy hNcopy_sub hNcopy_foreign hFactory k)
  exact ⟨sepEnlargedNhd OG N₀ G_W,
    swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope Q hN₀_disj hN₀_small hGW_sub
      hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B (hBatch OG N₀ G_W Q)⟩

/-- Exact top-level Frontier #4 reduction from single-grope balanced caps + two-round
core-level even-only local balanced separation (with automatic exterior collar standardization
and `ProperThin4D` normal thinning). -/
theorem swarm_crossShell_p1b_sep_v2_of_singleGrope_coreLevel
    (hSingle : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
      (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hNlf : LocallyFinite N₀)
      (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
      (_Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
      (Ncopy : OG.κ → Set M)
      (_hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k)
      (_hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)),
      ∀ k, Nonempty (SwarmSepSingleGropeBalancedCaps Q k))
    (hCore : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      CrossShellEvenOnlyCoreSepHyp Q) :
    P1BHeight2CoreCapSeparationV3_v2 := by
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw _hCapBody hInner_GW Q hNlf Cgen Ctf Ncopy hNcopy_sub
    hNcopy_foreign hFactory
  let B k := Classical.choice (hSingle OG N₀ G_W Q hN₀_disj hN₀_small hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hNlf Cgen Ctf Ncopy hNcopy_sub hNcopy_foreign hFactory k)
  exact ⟨sepEnlargedNhd OG N₀ G_W,
    swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_coreLevel Q hN₀_disj hN₀_small hGW_sub
      hGW_int hN₀_outer hN₀_other hBody_pw hInner_GW hNlf B (hCore OG N₀ G_W Q)⟩

/-- Direct bridge to sibling AGY #19's `V2AssemblyLocalBatchSepHyp` and frozen `hP1B_v3`. -/
theorem swarm_crossShell_hP1B_v3_of_v2Assembly
    (hBatch : V2AssemblyLocalBatchSepHyp)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2
    (swarm_v2Assembly_p1b_sep_of_localBatch hBatch) hAssembly

/-- Exact bridge from `swarm_crossShell_p1b_sep_v2_of_singleGrope` to unchanged frozen `hP1B_v3`. -/
theorem swarm_crossShell_hP1B_v3_of_singleGrope
    (hSingle : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
      (_hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hNlf : LocallyFinite N₀)
      (Cgen : ∀ k, V3PreparedTransverseCaps Q k)
      (_Ctf : ∀ k, V3PreparedTripleFreeCaps (Cgen k))
      (Ncopy : OG.κ → Set M)
      (_hNcopy_sub : ∀ k, Ncopy k ⊆ N₀ k)
      (_hNcopy_foreign : ∀ k l, k ≠ l → Disjoint (Ncopy k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hFactory : ∀ k, HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 (Ncopy k)),
      ∀ k, Nonempty (SwarmSepSingleGropeBalancedCaps Q k))
    (hBatch : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M) (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (Q : P1BGeometricHandoffV3 OG N₀ G_W),
      CrossShellThreePassBalancedSepHyp Q)
    (hAssembly : P1BSeparatedGeometricTowerAssemblyV3_v2) : hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2
    (swarm_crossShell_p1b_sep_v2_of_singleGrope hSingle hBatch) hAssembly

end P1BExports

/-! ## Part 6 — End-to-End Multi-Crossing Infinite-Shell Assembly via `IterElim4D` -/

section IsolatedMultiCrossingGlobal

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Specification of an infinite locally finite family of isolated pairwise transverse
cross-grope cap intersections on `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k`: each crossing
cap `d` is paired with a unique even-shell target cap `t` (`t.1 ≠ d.1`, arbitrary finite number
of transverse simple crossings `N_t ≥ 0` with arbitrary nonzero algebraic intersection number!),
and all non-paired cap pairs are already core-disjoint. -/
structure CrossShellIsolatedMultiCrossings
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k) where
  isCross : (Σ k, Height2CapIndex (G_W k)) → Prop
  target : ∀ d, isCross d → Σ k, Height2CapIndex (G_W k)
  target_ne_grope : ∀ d hd, (target d hd).1 ≠ d.1
  target_even : ∀ d hd, sepGropeShell OG (target d hd).1 % 2 = 0
  target_not_cross : ∀ d hd, ¬ isCross (target d hd)
  target_inj : ∀ d₁ hd₁ d₂ hd₂, target d₁ hd₁ = target d₂ hd₂ → d₁ = d₂
  cross_fin : ∀ d hd, {x : ClosedD2 |
    ((B d.1).cap d.2).disc.core x ∈ range ((B (target d hd).1).cap (target d hd).2).disc.core}.Finite
  cross_fin_F : ∀ d hd, {u : ClosedD2 |
    ((B (target d hd).1).cap (target d hd).2).disc.core u ∈ range ((B d.1).cap d.2).disc.core}.Finite
  cross_transv : ∀ d hd (x u : ClosedD2),
    ((B d.1).cap d.2).disc.core x = ((B (target d hd).1).cap (target d hd).2).disc.core u →
    manifoldTransverseSign4D P.orient
      (discCoreMap4D ((B d.1).cap d.2).disc)
      (discCoreMap4D ((B (target d hd).1).cap (target d hd).2).disc) x.1 u.1 ≠ 0
  cross_Dsimple : ∀ d hd (x u : ClosedD2),
    ((B d.1).cap d.2).disc.core x = ((B (target d hd).1).cap (target d hd).2).disc.core u →
    ∀ w : ClosedD2, w ≠ x → ((B d.1).cap d.2).disc.core w ≠ ((B d.1).cap d.2).disc.core x
  cross_Fsimple : ∀ d hd (x u : ClosedD2),
    ((B d.1).cap d.2).disc.core x = ((B (target d hd).1).cap (target d hd).2).disc.core u →
    ∀ v : ClosedD2, v ≠ u →
      ((B (target d hd).1).cap (target d hd).2).disc.core v ≠
        ((B (target d hd).1).cap (target d hd).2).disc.core u
  other_core_disj : ∀ j₁ j₂ : Σ k, Height2CapIndex (G_W k), j₁ ≠ j₂ →
    (∀ h₁ : isCross j₁, j₂ ≠ target j₁ h₁) →
    (∀ h₂ : isCross j₂, j₁ ≠ target j₂ h₂) →
    Disjoint (range ((B j₁.1).cap j₁.2).disc.core) (range ((B j₂.1).cap j₂.2).disc.core)

/-- **End-to-End Infinite-Shell Balanced Multi-Crossing Elimination
(`swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings`)**:
Eliminates ALL arbitrary finite crossing counts `N_d ≥ 0` simultaneously across ALL infinitely
many `r`-shells `q : ℕ` (including nonzero algebraic intersection numbers!) via pairwise-disjoint
open rooms (`sepLocallyFinite_disjointOpen`) + `swarm_crossShell_eliminate_all_crossings_balanced_ST`,
outputting a literal **`Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`**! -/
theorem swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hBody_pw : Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (hNlf : LocallyFinite N₀)
    (B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k)
    (X : CrossShellIsolatedMultiCrossings Q B)
    (hOracle : ∀ d (hd : X.isCross d) (W : Set M),
      IsOpen W →
      ((B (X.target d hd).1).cap (X.target d hd).2).disc.core ''
        {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ W →
      ∀ Z : Set M, IsClosed Z →
        Disjoint Z (range (height2CapBoundary (G_W (X.target d hd).1) (X.target d hd).2).map) →
        CrossShellCleanDualOracle P.orient ((B (X.target d hd).1).cap (X.target d hd).2) W Z) :
    Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := Σ k, Height2CapIndex (G_W k)
  let I_act := {d : J // ∃ hd : X.isCross d,
    (range ((B d.1).cap d.2).disc.core ∩
      range ((B (X.target d hd).1).cap (X.target d hd).2).disc.core).Nonempty}
  let hBand_N0 (k : OG.κ) : N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hN₀_small k) (hGW_sub k (sepGropeAnchor_mem_carrier G_W k))
  let AllBodies : Set M := ⋃ l : OG.κ, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  have hAllBodies_cl : IsClosed AllBodies :=
    (hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
      (hGW_sub l)).isClosed_iUnion fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed
  let AllDuals : Set M := ⋃ l : OG.κ, range (Q.dual l).framing
  have hAllDuals_cl : IsClosed AllDuals :=
    (hNlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let CB (j : J) : Set M :=
    range ((B j.1).cap j.2).disc.core ∪ range (height2CapBoundary (G_W j.1) j.2).map
  have hCB_cpt (j : J) : IsCompact (CB j) :=
    (isCompact_range ((B j.1).cap j.2).disc.core.continuous).union
      (isCompact_range (height2CapBoundary (G_W j.1) j.2).isEmbedding.continuous)
  have hCB_sub_fr (j : J) : CB j ⊆ range ((B j.1).cap j.2).disc.framing :=
    union_subset ((B j.1).cap j.2).disc.range_core_subset
      (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, ((B j.1).cap j.2).disc.agrees_boundary q⟩)
  have hCB_disj_of_core : ∀ {j₁ j₂ : J}, j₁ ≠ j₂ →
      Disjoint (range ((B j₁.1).cap j₁.2).disc.core) (range ((B j₂.1).cap j₂.2).disc.core) →
      Disjoint (CB j₁) (CB j₂) := by
    intro j₁ j₂ hne hcore
    have hbdy : Disjoint (range (height2CapBoundary (G_W j₁.1) j₁.2).map)
        (range (height2CapBoundary (G_W j₂.1) j₂.2).map) := by
      by_cases hk : j₁.1 = j₂.1
      · rcases j₁ with ⟨k₁, i₁⟩; rcases j₂ with ⟨k₂, i₂⟩; dsimp only at hk; subst hk
        exact height2CapBoundaries_pairwise (G_W k₁) (fun e => hne (by cases e; rfl))
      · exact (hBody_pw hk).mono (height2CapBoundary_subset_body _ _) (height2CapBoundary_subset_body _ _)
    exact (Disjoint.union_right hcore
      ((SwarmSepSingleGropeBalancedCaps.cap_disjoint_other_boundary B hBody_pw j₁ j₂ hne).mono_left
        ((B j₁.1).cap j₁.2).disc.range_core_subset)).union_left
      (Disjoint.union_right
        ((SwarmSepSingleGropeBalancedCaps.cap_disjoint_other_boundary B hBody_pw j₂ j₁ hne.symm).mono_left
          ((B j₂.1).cap j₂.2).disc.range_core_subset).symm hbdy)
  have hJ_lf : LocallyFinite CB :=
    (cs_locallyFinite_capFamily hNlf (fun k i => (B k).cap i) (fun k i => (B k).cap_sub i)).subset
      hCB_sub_fr
  let PairSet (d : I_act) : Set M := CB d.1 ∪ CB (X.target d.1 d.2.1)
  have hPair_cpt (d : I_act) : IsCompact (PairSet d) :=
    (hCB_cpt d.1).union (hCB_cpt (X.target d.1 d.2.1))
  have hPair_lf : LocallyFinite PairSet := by
    have hT_inj : Function.Injective (fun d : I_act => X.target d.1 d.2.1) :=
      fun d₁ d₂ h => Subtype.ext (X.target_inj d₁.1 d₁.2.1 d₂.1 d₂.2.1 h)
    intro x
    obtain ⟨V₁, hV1, hF1⟩ := (hJ_lf.comp_injective Subtype.val_injective) x
    obtain ⟨V₂, hV2, hF2⟩ := (hJ_lf.comp_injective hT_inj) x
    refine ⟨V₁ ∩ V₂, inter_mem hV1 hV2, (hF1.union hF2).subset ?_⟩
    rintro d ⟨y, hy1 | hy2, hyV1, hyV2⟩
    · exact Or.inl ⟨y, hy1, hyV1⟩
    · exact Or.inr ⟨y, hy2, hyV2⟩
  have hPair_pw : Pairwise (fun d₁ d₂ : I_act => Disjoint (PairSet d₁) (PairSet d₂)) := by
    intro d₁ d₂ hne
    have hd_ne : d₁.1 ≠ d₂.1 := fun h => hne (Subtype.ext h)
    have ht_ne : X.target d₁.1 d₁.2.1 ≠ X.target d₂.1 d₂.2.1 :=
      fun h => hd_ne (X.target_inj _ _ _ _ h)
    refine Disjoint.union_left
      (Disjoint.union_right
        (hCB_disj_of_core hd_ne (X.other_core_disj d₁.1 d₂.1 hd_ne
          (fun _ h => X.target_not_cross d₁.1 d₁.2.1 (h ▸ d₂.2.1))
          (fun _ h => X.target_not_cross d₂.1 d₂.2.1 (h ▸ d₁.2.1))))
        (hCB_disj_of_core (fun h => X.target_not_cross d₂.1 d₂.2.1 (h ▸ d₁.2.1))
          (X.other_core_disj d₁.1 (X.target d₂.1 d₂.2.1)
            (fun h => X.target_not_cross d₂.1 d₂.2.1 (h ▸ d₁.2.1))
            (fun _ => ht_ne.symm)
            (fun h => absurd h (X.target_not_cross d₂.1 d₂.2.1)))))
      (Disjoint.union_right
        (hCB_disj_of_core (fun h => X.target_not_cross d₁.1 d₁.2.1 (h ▸ d₂.2.1))
          (X.other_core_disj (X.target d₁.1 d₁.2.1) d₂.1
            (fun h => X.target_not_cross d₁.1 d₁.2.1 (h ▸ d₂.2.1))
            (fun h => absurd h (X.target_not_cross d₁.1 d₁.2.1))
            (fun _ => ht_ne)))
        (hCB_disj_of_core ht_ne
          (X.other_core_disj (X.target d₁.1 d₁.2.1) (X.target d₂.1 d₂.2.1) ht_ne
            (fun h => absurd h (X.target_not_cross d₁.1 d₁.2.1))
            (fun h => absurd h (X.target_not_cross d₂.1 d₂.2.1)))))
  let NonPair (d : I_act) : Set M :=
    ⋃ j : {j : J // j ≠ d.1 ∧ j ≠ X.target d.1 d.2.1}, CB j.1
  have hNonPair_cl (d : I_act) : IsClosed (NonPair d) :=
    (hJ_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hCB_cpt j.1).isClosed
  have hAdj (d : I_act) :
      sepGropeShell OG d.1.1 ≤ sepGropeShell OG (X.target d.1 d.2.1).1 + 1 ∧
      sepGropeShell OG (X.target d.1 d.2.1).1 ≤ sepGropeShell OG d.1.1 + 1 := by
    obtain ⟨x, hx1, hx2⟩ := d.2.2
    exact shellIdx_diff_le_one_of_inter (hN₀_small d.1.1) (hN₀_small (X.target d.1 d.2.1).1)
      (hGW_sub _ (sepGropeAnchor_mem_carrier G_W _))
      (hGW_sub _ (sepGropeAnchor_mem_carrier G_W _))
      ((B d.1.1).cap_sub d.1.2 (((B d.1.1).cap d.1.2).disc.range_core_subset hx1))
      ((B _).cap_sub _ (((B _).cap _).disc.range_core_subset hx2))
  have hTargetBand_sub (d : I_act) :
      sepShellBand δ_out (sepGropeShell OG (X.target d.1 d.2.1).1) ⊆
        sepShellBand δ_out (sepGropeShell OG d.1.1) := by
    have he := X.target_even d.1 d.2.1
    obtain ⟨h1, h2⟩ := hAdj d
    set q := sepGropeShell OG (X.target d.1 d.2.1).1 / 2
    rw [show sepGropeShell OG (X.target d.1 d.2.1).1 = 2 * q by omega, cs_sepShellBand_even_eq]
    by_cases hEq : sepGropeShell OG d.1.1 = 2 * q
    · rw [hEq, cs_sepShellBand_even_eq]
    · by_cases hgt : sepGropeShell OG d.1.1 = 2 * q + 1
      · rw [hgt, cs_sepShellBand_odd_eq]; exact sepEvenBand_subset_sepOddBand_left δ_out q
      · have hlt : sepGropeShell OG d.1.1 = 2 * (q - 1) + 1 ∧ q = (q - 1) + 1 := by omega
        rw [hlt.1, cs_sepShellBand_odd_eq, hlt.2]
        exact sepEvenBand_subset_sepOddBand_right δ_out (q - 1)
  let U_pair (d : I_act) : Set M :=
    (r ⁻¹' sepShellBand δ_out (sepGropeShell OG d.1.1) ∩ OG.obstacleWExtᶜ) \
      (AllDuals ∪ NonPair d)
  have hUpair_open (d : I_act) : IsOpen (U_pair d) :=
    (((isOpen_sepShellBand δ_out _).preimage P.continuous_r).inter
      OG.isClosed_obstacleWExt.isOpen_compl).sdiff (hAllDuals_cl.union (hNonPair_cl d))
  have hPair_sub_U (d : I_act) : PairSet d ⊆ U_pair d := by
    rintro x (hxD | hxT)
    · refine ⟨⟨hBand_N0 d.1.1 ((B d.1.1).cap_sub d.1.2 (hCB_sub_fr d.1 hxD)),
        (B d.1.1).range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub d.1.2
          (hCB_sub_fr d.1 hxD)⟩, ?_⟩
      rintro (hDu | hNP)
      · rcases mem_iUnion.mp hDu with ⟨l, hl⟩
        exact Set.disjoint_left.mp ((B d.1.1).cap_dual d.1.2 l) (hCB_sub_fr d.1 hxD) hl
      · rcases mem_iUnion.mp hNP with ⟨⟨j, hjd, hjt⟩, hjx⟩
        exact Set.disjoint_left.mp (hCB_disj_of_core hjd.symm
          (X.other_core_disj d.1 j hjd.symm (fun _ => hjt)
            (fun hj h => X.target_not_cross j hj (h ▸ d.2.1)))) hxD hjx
    · refine ⟨⟨hTargetBand_sub d (hBand_N0 _ ((B _).cap_sub _ (hCB_sub_fr _ hxT))),
        (B _).range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub _
          (hCB_sub_fr _ hxT)⟩, ?_⟩
      rintro (hDu | hNP)
      · rcases mem_iUnion.mp hDu with ⟨l, hl⟩
        exact Set.disjoint_left.mp ((B _).cap_dual _ l) (hCB_sub_fr _ hxT) hl
      · rcases mem_iUnion.mp hNP with ⟨⟨j, hjd, hjt⟩, hjx⟩
        exact Set.disjoint_left.mp (hCB_disj_of_core hjt.symm
          (X.other_core_disj (X.target d.1 d.2.1) j hjt.symm
            (fun ht => absurd ht (X.target_not_cross d.1 d.2.1))
            (fun hj h => hjd (X.target_inj j hj d.1 d.2.1 h.symm)))) hxT hjx
  obtain ⟨W_pair, hW_open, hP_W, hW_U, hW_pw⟩ :=
    sepLocallyFinite_disjointOpen PairSet U_pair hPair_cpt hPair_lf hPair_pw hUpair_open hPair_sub_U
  -- Inside each pairwise-disjoint clean open room `W_pair d \ AllBodies`,
  -- thin `(B d.1).cap d.2` into `W_pair d` and eliminate ALL crossings against `X.target d.1 d.2.1`!
  have hSep_ex : ∀ d : I_act,
      ∃ D_sep : SmoothCap4D (height2CapBoundary (G_W d.1.1) d.1.2),
        Disjoint (range D_sep.disc.core)
          (range ((B (X.target d.1 d.2.1).1).cap (X.target d.1 d.2.1).2).disc.core) ∧
        D_sep.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ W_pair d \ AllBodies ∧
        range D_sep.disc.core ⊆ W_pair d ∧
        (∀ u v, u ≠ v → D_sep.disc.core u = D_sep.disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_sep.disc) (discCoreMap4D D_sep.disc) u.1 v.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_sep.disc.core p.1 = D_sep.disc.core p.2}.Finite ∧
        (∀ x y z, x ≠ y → x ≠ z → y ≠ z → D_sep.disc.core x = D_sep.disc.core y →
          D_sep.disc.core x ≠ D_sep.disc.core z) ∧
        discSelfInterSignSum P.orient D_sep.disc = 0 := by
    intro d
    let D₀ := (B d.1.1).cap d.1.2
    let F₀ := (B (X.target d.1 d.2.1).1).cap (X.target d.1 d.2.1).2
    let Wc : Set M := W_pair d \ AllBodies
    have hWc_open : IsOpen Wc := (hW_open d).sdiff hAllBodies_cl
    obtain ⟨D₁, hD1_W, _hD1_sub, hD1_open, hD1_map, hD1_core, _⟩ :=
      D₀.exists_thinning_into_open (hW_open d) ((subset_union_left : CB d.1 ⊆ PairSet d).trans (hP_W d))
    have hD1_open_Wc : D₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Wc :=
      fun _ hx => ⟨hD1_W (image_subset_range _ _ hx), fun hB => by
        rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp ((B d.1.1).cap_open_body d.1.2 l) (hD1_open hx) hl⟩
    have hF0_open_Wc : F₀.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ Wc := by
      rintro _ ⟨u, huO, rfl⟩
      refine ⟨hP_W d (Or.inr (Or.inl ⟨u, rfl⟩)), fun hB => ?_⟩
      rcases mem_iUnion.mp hB with ⟨l, hl⟩
      exact Set.disjoint_left.mp ((B _).cap_open_body _ l)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), huO, rfl⟩ hl
    have htd_ne : X.target d.1 d.2.1 ≠ d.1 := fun h => X.target_ne_grope d.1 d.2.1 (congrArg Sigma.fst h)
    obtain ⟨D_sep, hSep_disj, hSep_open, hSep_rng, _, hSep_sign, hSep_fin, hSep_nt, hSep_bal⟩ :=
      swarm_crossShell_eliminate_all_crossings_balanced_ST P.orient F₀
        ((B _).cap_finite _) hWc_open isCompact_empty hF0_open_Wc (Set.disjoint_empty _)
        ((SwarmSepSingleGropeBalancedCaps.cap_disjoint_other_boundary B hBody_pw _ _ htd_ne).mono_left
          F₀.disc.range_core_subset).symm
        (Set.disjoint_left.mpr fun _ hx hW => hW.2 (mem_iUnion.mpr ⟨_, height2CapBoundary_subset_body _ _ hx⟩))
        ((hBody_pw (X.target_ne_grope d.1 d.2.1)).mono
          (height2CapBoundary_subset_body _ _) (height2CapBoundary_subset_body _ _))
        (Set.empty_disjoint _)
        (hOracle d.1 d.2.1 Wc hWc_open hF0_open_Wc)
        D₁ hD1_open_Wc
        (fun x y hxy hEq => by
          rw [hD1_map]; rw [hD1_core x, hD1_core y] at hEq; exact (B d.1.1).cap_sign d.1.2 x y hxy hEq)
        (by simpa only [hD1_core] using (B d.1.1).cap_finite d.1.2)
        (fun x y z hxy hxz hyz hEq => by
          rw [hD1_core x, hD1_core y] at hEq; rw [hD1_core x, hD1_core z]
          exact (B d.1.1).cap_no_triple d.1.2 x y z hxy hxz hyz hEq)
        (by simpa only [hD1_core] using X.cross_fin d.1 d.2.1)
        (by
          have hr : range D₁.disc.core = range D₀.disc.core := congrArg range (funext hD1_core)
          simpa only [hr] using X.cross_fin_F d.1 d.2.1)
        (fun x u hEq => by
          rw [hD1_map]; rw [hD1_core x] at hEq; exact X.cross_transv d.1 d.2.1 x u hEq)
        (fun x u hEq w hwx => by
          rw [hD1_core x] at hEq; rw [hD1_core w, hD1_core x]; exact X.cross_Dsimple d.1 d.2.1 x u hEq w hwx)
        (fun x u hEq v hvu => by
          rw [hD1_core x] at hEq; exact X.cross_Fsimple d.1 d.2.1 x u hEq v hvu)
    refine ⟨D_sep, hSep_disj, hSep_open,
      D_sep.disc.range_core_subset.trans (hSep_rng.trans (union_subset hD1_W (sdiff_subset.trans sdiff_subset))),
      hSep_sign, hSep_fin, hSep_nt,
      hSep_bal.trans ((cs_coreMap_balance_eq P.orient hD1_map).trans ((B d.1.1).cap_balance d.1.2))⟩
  choose D_sep hSep_disj hSep_open hSep_W hSep_sign hSep_fin hSep_nt hSep_bal using hSep_ex
  let C_final : ∀ k (i : Height2CapIndex (G_W k)), SmoothCap4D (height2CapBoundary (G_W k) i) :=
    fun k i =>
      if h : ∃ hd : X.isCross ⟨k, i⟩,
          (range ((B k).cap i).disc.core ∩
            range ((B (X.target ⟨k, i⟩ hd).1).cap (X.target ⟨k, i⟩ hd).2).disc.core).Nonempty then
        D_sep ⟨⟨k, i⟩, h.1, h.2⟩
      else (B k).cap i
  apply sepBalancedCaps_of_local_surgery Q hN₀_disj hN₀_small hGW_sub hN₀_outer hN₀_other
    hBody_pw hInner_GW hNlf C_final
  · intro k i; dsimp only [C_final]; split_ifs with h
    · exact (hSep_open ⟨⟨k, i⟩, h.1, h.2⟩).trans (sdiff_subset.trans ((hW_U _).trans (sdiff_subset.trans inter_subset_left)))
    · exact (image_subset_range _ _).trans (((B k).cap_sub i).trans (hBand_N0 k))
  · intro k i; dsimp only [C_final]; split_ifs with h
    · exact (hSep_open ⟨⟨k, i⟩, h.1, h.2⟩).trans (sdiff_subset.trans ((hW_U _).trans (sdiff_subset.trans inter_subset_right)))
    · exact (B k).cap_open_ext i
  · intro k i l; dsimp only [C_final]; split_ifs with h
    · exact Set.disjoint_left.mpr fun _ hx hb => (hSep_open _ hx).2 (mem_iUnion.mpr ⟨l, hb⟩)
    · exact (B k).cap_open_body i l
  · intro k i l; dsimp only [C_final]; split_ifs with h
    · exact Set.disjoint_left.mpr fun _ hx hd =>
        (hW_U _ (hSep_open _ hx).1).2 (Or.inl (mem_iUnion.mpr ⟨l, hd⟩))
    · exact ((B k).cap_dual i l).mono_left (image_subset_range _ _)
  · rintro j₁ j₂ hne _ _
    dsimp only [C_final]
    by_cases h1 : ∃ hd : X.isCross j₁, (range ((B j₁.1).cap j₁.2).disc.core ∩
        range ((B (X.target j₁ hd).1).cap (X.target j₁ hd).2).disc.core).Nonempty <;>
    by_cases h2 : ∃ hd : X.isCross j₂, (range ((B j₂.1).cap j₂.2).disc.core ∩
        range ((B (X.target j₂ hd).1).cap (X.target j₂ hd).2).disc.core).Nonempty
    · rw [dite_eq_left h1, dite_eq_left h2]
      exact (hW_pw (fun h => hne (congrArg Subtype.val h))).mono (hSep_W _) (hSep_W _)
    · rw [dite_eq_left h1, dite_eq_right h2]
      by_cases ht : j₂ = X.target j₁ h1.1
      · have hEqF : (B j₂.1).cap j₂.2 =
            (by rw [ht] : height2CapBoundary (G_W j₂.1) j₂.2 =
              height2CapBoundary (G_W (X.target j₁ h1.1).1) (X.target j₁ h1.1).2) ▸
            ((B (X.target j₁ h1.1).1).cap (X.target j₁ h1.1).2) := by subst ht; rfl
        have hRngEq : range ((B j₂.1).cap j₂.2).disc.core =
            range ((B (X.target j₁ h1.1).1).cap (X.target j₁ h1.1).2).disc.core := by
          subst ht; rfl
        rw [hRngEq]; exact hSep_disj ⟨j₁, h1.1, h1.2⟩
      · exact Set.disjoint_left.mpr fun _ hx1 hx2 =>
          (hW_U _ (hSep_W _ hx1)).2 (Or.inr (mem_iUnion.mpr ⟨⟨j₂, hne.symm, ht⟩, Or.inl hx2⟩))
    · rw [dite_eq_right h1, dite_eq_left h2]
      by_cases ht : j₁ = X.target j₂ h2.1
      · have hRngEq : range ((B j₁.1).cap j₁.2).disc.core =
            range ((B (X.target j₂ h2.1).1).cap (X.target j₂ h2.1).2).disc.core := by
          subst ht; rfl
        rw [hRngEq]; exact (hSep_disj ⟨j₂, h2.1, h2.2⟩).symm
      · exact Set.disjoint_left.mpr fun _ hx1 hx2 =>
          (hW_U _ (hSep_W _ hx2)).2 (Or.inr (mem_iUnion.mpr ⟨⟨j₁, hne, ht⟩, Or.inl hx1⟩))
    · rw [dite_eq_right h1, dite_eq_right h2]
      by_cases h1c : ∃ hd : X.isCross j₁, j₂ = X.target j₁ hd
      · rcases h1c with ⟨hd, rfl⟩
        rw [Set.disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
        intro x hx; exact h1 ⟨hd, x, hx⟩
      · by_cases h2c : ∃ hd : X.isCross j₂, j₁ = X.target j₂ hd
        · rcases h2c with ⟨hd, rfl⟩
          rw [Set.disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
          intro x hx; exact h2 ⟨hd, x, hx.2, hx.1⟩
        · exact X.other_core_disj j₁ j₂ hne
            (fun hd h => h1c ⟨hd, h⟩) (fun hd h => h2c ⟨hd, h⟩)
  · intro k i u v huv hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h
    · exact hSep_sign _ u v huv hEq
    · exact (B k).cap_sign i u v huv hEq
  · intro k i; dsimp only [C_final]; split_ifs with h
    · exact hSep_fin _
    · exact (B k).cap_finite i
  · intro k i x y z hxy hxz hyz hEq; dsimp only [C_final] at hEq ⊢; split_ifs at hEq ⊢ with h
    · exact hSep_nt _ x y z hxy hxz hyz hEq
    · exact (B k).cap_no_triple i x y z hxy hxz hyz hEq
  · intro k i; dsimp only [C_final]; split_ifs with h
    · exact hSep_bal _
    · exact (B k).cap_balance i

end IsolatedMultiCrossingGlobal

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_crossShell_thinProper_preserves_balance
#print axioms Poincare4DModern.Core.swarm_crossShell_openRoom_evenWindow_balancedPush
#print axioms Poincare4DModern.Core.crossShellEvenOnly_of_coreLevel
#print axioms Poincare4DModern.Core.swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly
#print axioms Poincare4DModern.Core.swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_coreLevel
#print axioms Poincare4DModern.Core.swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope
#print axioms Poincare4DModern.Core.swarm_crossShell_v3BalancedCoreCaps_v2_separatedFrames
#print axioms Poincare4DModern.Core.swarm_crossShell_p1b_sep_v2_of_singleGrope
#print axioms Poincare4DModern.Core.swarm_crossShell_p1b_sep_v2_of_singleGrope_coreLevel
#print axioms Poincare4DModern.Core.swarm_crossShell_hP1B_v3_of_v2Assembly
#print axioms Poincare4DModern.Core.swarm_crossShell_hP1B_v3_of_singleGrope
#print axioms Poincare4DModern.Core.swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings
