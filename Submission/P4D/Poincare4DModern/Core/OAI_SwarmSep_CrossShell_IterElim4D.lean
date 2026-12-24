import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorTorus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Cross-Shell Separation Engine (Part 3) — V3 Self-Disjoint Dual Contraction, Balanced Crossing Elimination & Iteration

Connects the hot exterior linking-torus engine (`OAI_SwarmSep_ExteriorTorus4D`), balanced
asymmetric surface contraction (`OAI_SwarmSep_AsymBalance4D`), and Part-2 balanced tubing
(`OAI_SwarmSep_CrossShell_ExteriorTube4D`) into four 100% unconditional theorems:

1. **Self-Disjoint V3 Exterior Dual Contraction
   (`swarm_crossShell_v3_selfDisjoint_dualContraction_ST`)**:
   Given a height-2 grope `G_W k` and a standardized collar pair `(D_self, D_dual)` with
   disjoint full frames on handle `(i.1, h)`, constructs `(b_merid, P₂, D_merid, D_contr, V_seam)`
   strictly inside `U_amb \ (AllBodies ∪ Z_avoid)` such that:
   - `D_merid` is globally injective, hits `D_self.disc.core` at a unique transverse point
     `(u_hit, 0)` with `|sign| = 1`, AND avoids `range D_self.disc.core` on its full outer
     collar `{2/3 ≤ ‖p.1‖}`;
   - `D_contr` is **algebraically balanced (`discSelfInterSignSum = 0`)**, self-transverse,
     finite, triple-free, open-interior disjoint from `D_merid`, AND **strictly disjoint from
     `range D_self.disc.core`** (`Disjoint (range D_contr.disc.framing) (range D_self.disc.core)`);
   - `V_seam` is an open neighborhood of `range b_merid.map` inside
     `U_amb \ (AllBodies ∪ Z_avoid ∪ range D_self.disc.core)`.
2. **Unconditional V3 Cross-Grope Balanced Single-Crossing Elimination
   (`swarm_crossShell_v3_eliminate_single_crossing_balanced_ST`)**:
   Eliminates ANY simple transverse crossing `(y_D, x_start)` between a balanced cap
   `D : SmoothCap4D b_D` (avoiding `range D_dual.disc.framing` and `torus(k, i.1, h)`) and
   a collar-standardized cap `D_self` of `G_W k`, inside `U_room := U_amb_clean ∪ U_D_open`,
   strictly preserving `cap_sign`, `cap_finite`, `cap_no_triple`,
   `discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D.disc`,
   outer collar agreement, compact obstacle avoidance `C_avoid`, local core-map agreement on
   every remaining crossing, AND strict cardinality drop `card(cross(D_out, D_self)) < card(cross(D, D_self))`!
3. **Unconditional Iterated Balanced Multi-Crossing Elimination
   (`swarm_crossShell_eliminate_all_crossings_balanced_ST`)**:
   Strong induction on the finite crossing count `N = card {u | D.disc.core u ∈ range F.core}`
   eliminating ALL `N` transverse crossings between `D` and `F` given a clean exterior dual
   contraction supplier `CrossShellCleanDualOracle`, preserving `U_room`, `C_avoid`, exact outer
   collar agreement, `cap_sign`, `cap_finite`, `cap_no_triple`, and exact `discSelfInterSignSum`.
4. **Formal Non-Embedded Dual Collision Obstruction
   (`swarm_crossShell_nonEmbeddedDual_collision_obstruction`)**:
   Self-contained theorem proving via `disc_parallelOffset_signs` that whenever a dual cap
   `D_dual` of `SwarmSepSingleGropeBalancedCaps Q k` possesses a transverse self-double-point,
   every sufficiently small normal pushoff `discOffsetCore4D D_dual.disc w` intersects
   `range D_dual.disc.core`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Dual Cap Indexing & Annular Normal Thinning Helper -/

section Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Dual top-cap index on the same Stage-2 punctured torus handle (`basisA ↔ basisB`). -/
def crossShellCapDualIndex {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) : Height2CapIndex G :=
  ⟨i.1, i.2.elim Sum.inr Sum.inl⟩

lemma crossShellCapDualIndex_ne {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    crossShellCapDualIndex G i ≠ i := by
  rcases i with ⟨br, a⟩
  cases a with
  | inl l => intro h; cases h
  | inr l => intro h; cases h

lemma crossShellCapHandle_dual {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    crossShellCapHandle G (crossShellCapDualIndex G i) = crossShellCapHandle G i := by
  rcases i with ⟨br, a⟩
  cases a <;> rfl

lemma crossShellCapSide_dual {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    crossShellCapSide G (crossShellCapDualIndex G i) = !(crossShellCapSide G i) := by
  rcases i with ⟨br, a⟩
  cases a <;> rfl

lemma crossShell_core_eq_map {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

/-- Normal-thinning of an injective `SmoothCap4D` to make its full framing on the closed
annulus `{r_lo ≤ ‖p.1‖}` strictly disjoint from a closed set `A` avoiding both the core annulus
`{r_lo ≤ ‖u‖}` and the attaching boundary `range b.map`, while preserving global injectivity,
core map, and range/open-interior inclusions. -/
private lemma crossShell_thinNormal_avoid_closed_annulus
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    (r_lo : ℝ) (hr_lo1 : r_lo < 1)
    (A : Set M) (hA_closed : IsClosed A)
    (hCore_disj : ∀ u : ClosedD2, r_lo ≤ ‖(u : Euc2)‖ → C.disc.core u ∉ A)
    (hBdy_disj : Disjoint (range b.map) A) :
    ∃ D : SmoothCap4D b,
      Function.Injective D.disc.framing ∧
      range D.disc.framing ⊆ range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | r_lo ≤ ‖(p.1 : Euc2)‖}) A := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact
  have hSatt_sub : S_att ⊆ C.disc.framing ⁻¹' Aᶜ := by
    intro p hp
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change C.disc.framing p ∉ A
    rw [C.disc.agrees_boundary q]
    exact fun hmem => Set.disjoint_left.mp hBdy_disj ⟨q, rfl⟩ hmem
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open
    (hA_closed.isOpen_compl.preimage C.disc.framing.continuous) hSatt_sub
  let R : ℝ := max (max (1 / 2) r_lo) (1 - η_b / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    ((le_max_left _ _).trans (le_max_left _ _))
  have hR1 : R < 1 := max_lt (max_lt (by norm_num) hr_lo1) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p ∉ A := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := lt_of_lt_of_le hR0 hp
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R := le_max_right _ _
      linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let L_ann : Set Euc4 :=
    euc2ProdToEuc4 '' ({u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ R} ×ˢ {(0 : Euc2)})
  have hLann_cpt : IsCompact L_ann := by
    have hcl : IsClosed {u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ R} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hsub : {u : Euc2 | r_lo ≤ ‖u‖ ∧ ‖u‖ ≤ R} ⊆ closedBall (0 : Euc2) R :=
      fun _ hu => mem_closedBall_zero_iff.mpr hu.2
    exact ((isCompact_closedBall (0 : Euc2) R).of_isClosed_subset hcl hsub |>.prod
      isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLann_sub : L_ann ⊆ C.disc.extMap ⁻¹' Aᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu_lo, hu_hi⟩, hv⟩, rfl⟩
    have hv0 : v = 0 := hv
    subst hv0
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hu_hi.trans hR1.le)⟩
    change C.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ A
    rw [C.disc.extMap_eq]
    exact hCore_disj a hu_lo
  obtain ⟨η, hη_pos, hη_sub⟩ := hLann_cpt.exists_thickening_subset_open
    (hA_closed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hLann_sub
  let ρ : ℝ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let D : SmoothCap4D b := C.thinNormal hρ0 hρ1 hR0 hR1
  have hD_inj : Function.Injective D.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : D.disc.extMap (handleToEuc4 p₁) = D.disc.extMap (handleToEuc4 p₂) := by
      rw [D.disc.extMap_eq, D.disc.extMap_eq, hEq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p₁)) =
      C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p₂)) at h1
    let mkH : StandardHandle → StandardHandle := fun p =>
      let s : ℝ := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      (p.1, ⟨s • p.2.1, by
        have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ R (handleToEuc4 p) = handleToEuc4 (mkH p) :=
      fun p => by simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hmk p₁, hmk p₂, C.disc.extMap_eq, C.disc.extMap_eq] at h1
    have hT := (hmk p₁).trans ((congrArg handleToEuc4 (hInj h1)).trans (hmk p₂).symm)
    have hinv := congrArg (thinNormalInv4D ρ R) hT
    rw [thinNormalMap4D_leftInv hρ0 hρ1, thinNormalMap4D_leftInv hρ0 hρ1] at hinv
    exact isEmbedding_handleToEuc4.injective hinv
  have hD_coreMap : discCoreMap4D D.disc = discCoreMap4D C.disc := by
    funext u
    change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  have hD_disj : Disjoint (D.disc.framing '' {p : StandardHandle | r_lo ≤ ‖(p.1 : Euc2)‖}) A := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_lo, rfl⟩ hA
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R
    · rw [C.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hpr] at hA
      have hth : scaleV4D ρ (handleToEuc4 p) ∈ Metric.thickening η L_ann := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨⟨hp_lo, hpr⟩, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        unfold scaleV4D handleToEuc4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at hle
        have hρle : ρ ≤ η / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact hη_sub hth hA
    · let s : ℝ := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCol_avoid q (le_of_not_ge hpr) hA
  exact ⟨D, hD_inj, C.thinNormal_range_subset hρ0 hρ1 hR0 hR1,
    C.thinNormal_open_subset hρ0 hρ1 hR0 hR1, C.thinNormal_core_eq hρ0 hρ1 hR0 hR1,
    hD_coreMap, hD_disj⟩

end Helpers

/-! ## Part 2 — Self-Disjoint V3 Exterior Dual Contraction & Single-Crossing Elimination -/

section V3ExteriorElim

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Self-Disjoint V3 Balanced Exterior Dual Contraction
(`swarm_crossShell_v3_selfDisjoint_dualContraction_ST`)**:
Given a collar-standardized dual pair `(D_self, D_dual)` on handle `(i.1, h)` of `G_W k`
with disjoint full frames (as produced by `SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars`),
constructs `(b_merid, P₂, D_merid, D_contr, V_seam)` strictly inside `U_amb \ (AllBodies ∪ Z_avoid)`
with:
- `D_contr` **balanced (`discSelfInterSignSum = 0`)**, self-transverse, finite, triple-free,
  AND **strictly disjoint from `range D_self.disc.core`**,
- `D_merid` globally injective, hitting `D_self.disc.core` at a unique transverse point
  `(u_hit, 0)` with `|sign| = 1`, AND avoiding `range D_self.disc.core` on `{2/3 ≤ ‖p.1‖}`,
- `V_seam` open containing `range b_merid.map` inside
  `U_amb \ (AllBodies ∪ Z_avoid ∪ range D_self.disc.core)`. -/
theorem swarm_crossShell_v3_selfDisjoint_dualContraction_ST
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (crossShellCapDualIndex (G_W k) i)))
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hSelf_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p =
        (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
          (extBasisModel4D (crossShellCapSide (G_W k) i) (collarLinMap Λ_s (handleToEuc4 p))))
    (hDual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p =
        (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
          (extBasisModel4D (!(crossShellCapSide (G_W k) i)) (collarLinMap Λ_d (handleToEuc4 p))))
    (hSelf_disj_dual : Disjoint (range D_self.disc.framing) (range D_dual.disc.framing))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : crossShellExtCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (Z_avoid : Set M) (hZ_closed : IsClosed Z_avoid)
    (hZ_tor : Disjoint Z_avoid
      ((height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) '' modelPuncturedTorus4D))
    (hZ_dual : Disjoint Z_avoid (range D_dual.disc.framing)) :
    ∃ (b_merid : FramedDiskBoundary M OG.obstacleW)
      (_P₂ : SmoothModelSurfaceStage4D b_merid)
      (D_merid : SmoothCap4D b_merid)
      (D_contr : SmoothCap4D b_merid)
      (V_seam : Set M),
      range D_merid.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_merid.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_merid.disc.framing) Z_avoid ∧
      Function.Injective D_merid.disc.framing ∧
      Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
        (range D_self.disc.core) ∧
      range D_contr.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_contr.disc.framing) Z_avoid ∧
      Disjoint (range D_contr.disc.framing) (range D_self.disc.core) ∧
      Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      IsOpen V_seam ∧ range b_merid.map ⊆ V_seam ∧ V_seam ⊆ U_amb ∧
      (∀ l, Disjoint V_seam (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint V_seam Z_avoid ∧ Disjoint V_seam (range D_self.disc.core) ∧
      (∃ u_hit : ClosedD2, (u_hit : Euc2) ∈ OpenD2 ∧
        (∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
          u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc)
          u_hit.1 0 ≠ 0) ∧
      (∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z) ∧
      discSelfInterSignSum P.orient D_contr.disc = 0 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S := height2BranchStage (G_W k) i.1
  let h := crossShellCapHandle (G_W k) i
  let side := crossShellCapSide (G_W k) i
  have hTorSubS : S.torusMap h '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) h).trans subset_union_right
  let RestBody : Set M := (G_W k).stage1.toThickened.thickening ∪
    ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus // br' ≠ i.1},
      (height2BranchStage (G_W k) br'.1).toThickened.thickening
  have hRest_closed : IsClosed RestBody := crossShell_isClosed_rest_of_body (G_W k) i.1
  let V_ext : Set M := (U_amb ∩ RestBodyᶜ) ∩ Z_avoidᶜ
  have hVext_open : IsOpen V_ext :=
    (hUamb_open.inter hRest_closed.isOpen_compl).inter hZ_closed.isOpen_compl
  have hVext_tor : S.torusMap h '' modelPuncturedTorus4D ⊆ V_ext := fun x hx =>
    ⟨⟨hUamb_core (by
        rcases i with ⟨br, _⟩
        cases br with
        | inl j => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩))
        | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩)),
      fun hr => Set.disjoint_left.mp (crossShell_stage2_torus_disjoint_rest (G_W k) i.1 h) hx hr⟩,
     fun hz => Set.disjoint_left.mp hZ_tor hz hx⟩
  have hVext_K : Disjoint V_ext OG.obstacleW :=
    hUamb_K.mono_left (inter_subset_left.trans inter_subset_left)
  have hVext_sdiff_body : ∀ l, Disjoint (V_ext \ S.toThickened.thickening)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => by
    by_cases hlk : l = k
    · subst hlk
      refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
        (crossShell_bodyCarrier_subset_branch_union_rest (G_W l) i.1)
      exact disjoint_compl_left.mono_left (sdiff_subset.trans (inter_subset_left.trans inter_subset_right))
    · exact (hUamb_foreign l hlk).mono_left (sdiff_subset.trans (inter_subset_left.trans inter_subset_left))
  obtain ⟨b_merid, P₂, D_merid0, K_A, _ε, _η, hP2g, _, _, _, _, _, _,
      hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hM0_disj_KA,
      hKA_rng_sub, hKA_open_sub, hKA_disj_P2, hHit0, hKA_sign, hKA_fin, hKA_nt⟩ :=
    exists_exterior_torus_stage_ST S h side D_self D_dual
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1
      hSelf_col hDual_col
      ((hSelf_body k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      ((hDual_body k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      V_ext hVext_open hVext_tor hVext_K
  have hKA_open_body : ∀ l, Disjoint (K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => (hDual_body l).mono_left hKA_open_sub
  have hKA_bdy_sub_P2 : range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆ P₂.toThickened.thickening :=
    P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩
  have hKA_full_body : ∀ l, Disjoint (range K_A.disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    ((hKA_open_body l).union_left ((hVext_sdiff_body l).mono_left (hKA_bdy_sub_P2.trans hP2_sub))).mono_left
      (sepCap_range_subset_open_union_boundary K_A)
  have hKA_full_U : range K_A.disc.framing ⊆ U_amb :=
    (sepCap_range_subset_open_union_boundary K_A).trans
      (union_subset (hKA_open_sub.trans hDual_open_U)
        (hKA_bdy_sub_P2.trans (hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)))))
  have hKA_full_Z : Disjoint (range K_A.disc.framing) Z_avoid :=
    hZ_dual.symm.mono_left hKA_rng_sub
  have hKA_full_self : Disjoint (range K_A.disc.framing) (range D_self.disc.core) :=
    (hSelf_disj_dual.symm.mono_left hKA_rng_sub).mono_right D_self.disc.range_core_subset
  -- Thin `K_A` off `range D_merid0.disc.core`
  have hM0_core_closed : IsClosed (range D_merid0.disc.core) :=
    (isCompact_range D_merid0.disc.core.continuous).isClosed
  have hSelf_core_closed : IsClosed (range D_self.disc.core) :=
    (isCompact_range D_self.disc.core.continuous).isClosed
  have hP2_tor_disj_M0core : Disjoint (P₂.torusMap ⟨0, P₂.genus_pos⟩ '' modelPuncturedTorus4D)
      (range D_merid0.disc.core) := by
    rw [Set.disjoint_left]
    rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · have hMemP2 : D_merid0.disc.core u ∈ P₂.toThickened.thickening := by
        rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hxT⟩)
      exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hMemP2
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ ⟨0, P₂.genus_pos⟩) hxT
        ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
  have hKA_coreBdy_sub : range K_A.disc.core ∪ range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆
      (range D_merid0.disc.core)ᶜ :=
    union_subset (fun _ hx hM => Set.disjoint_left.mp hM0_disj_KA hM hx)
      (fun _ hx hM => Set.disjoint_left.mp hP2_tor_disj_M0core
        ((P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ hx).1) hM)
  obtain ⟨K_A', hKA'_M0, hKA'_rng, hKA'_open, hKA'_coreMap, hKA'_coreEq, _⟩ :=
    K_A.exists_thinning_into_open hM0_core_closed.isOpen_compl hKA_coreBdy_sub
  -- Balanced asymmetric contraction of `P₂` inside `V_P2` strictly avoiding `range D_self.disc.core`!
  have hS_closed : IsClosed S.toThickened.thickening := S.toThickened.isCompact_thickening.isClosed
  let V_seam : Set M := (V_ext \ S.toThickened.thickening) \ range D_self.disc.core
  have hVseam_open : IsOpen V_seam := (hVext_open.sdiff hS_closed).sdiff hSelf_core_closed
  let V_P2 : Set M := V_seam \ range D_merid0.disc.core
  have hVP2_open : IsOpen V_P2 := hVseam_open.sdiff hM0_core_closed
  have hVP2_tor : ∀ j : Fin P₂.toThickened.genus, P₂.torusMap j '' modelPuncturedTorus4D ⊆ V_P2 := by
    intro j x hx
    have hj0 : j = ⟨0, P₂.genus_pos⟩ := Fin.ext (by omega)
    subst hj0
    have hMemP2 : x ∈ P₂.toThickened.thickening := by
      rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hx⟩)
    exact ⟨⟨hP2_sub hMemP2, fun hS => Set.disjoint_left.mp hP2_disj_self hMemP2 hS⟩,
      fun hM => Set.disjoint_left.mp hP2_tor_disj_M0core hx hM⟩
  have hVP2_K : Disjoint V_P2 OG.obstacleW :=
    hVext_K.mono_left (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))
  let CA_fam : ∀ j : Fin P₂.toThickened.genus, SmoothCap4D (P₂.toThickened.basisA j) := fun j =>
    (show (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j from Fin.ext (by omega)) ▸ K_A'
  have hCA_eq : ∀ j : Fin P₂.toThickened.genus,
      range (CA_fam j).disc.framing = range K_A'.disc.framing ∧
      (CA_fam j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        K_A'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u, (CA_fam j).disc.core u = K_A'.disc.core u) ∧
      discCoreMap4D (CA_fam j).disc = discCoreMap4D K_A'.disc := by
    intro j
    have hj0 : (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j := Fin.ext (by omega)
    subst hj0
    exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  obtain ⟨D_contr, r_col, hr_col, hContr_col, hContr_rng, hContr_open,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩ :=
    asymmetricContractSurfaceStageA_balanced P.orient P₂ CA_fam
      (fun j => by rw [(hCA_eq j).2.1]; exact hKA_disj_P2.mono_left hKA'_open)
      (fun j₁ j₂ hne => absurd (Fin.ext (by omega)) hne)
      (fun j x y hxy hEq => by
        rw [(hCA_eq j).2.2.2, hKA'_coreMap]
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact hKA_sign P.orient x y hxy hEq hDual_sign)
      (fun j => (hKA_fin hDual_fin).subset fun ⟨x, y⟩ ⟨hxy, hEq⟩ => by
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact ⟨hxy, hEq⟩)
      (fun j x y z hxy hxz hyz hEq hEq2 => by
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 z, hKA'_coreEq x, hKA'_coreEq z] at hEq2
        exact hKA_nt hDual_nt x y z hxy hxz hyz hEq hEq2)
      V_P2 hVP2_open hVP2_tor hVP2_K
  have hContr_U : range D_contr.disc.framing ⊆ U_amb :=
    hContr_rng.trans (union_subset
      (union_subset (hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)))
        (iUnion_subset fun j => by rw [(hCA_eq j).1]; exact hKA'_rng.trans hKA_full_U))
      (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)))))
  have hContr_body : ∀ l, Disjoint (range D_contr.disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    (Disjoint.union_left
      (Disjoint.union_left ((hVext_sdiff_body l).mono_left hP2_sub)
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact (hKA_full_body l).mono_left hKA'_rng))
      ((hVext_sdiff_body l).mono_left (sdiff_subset.trans sdiff_subset))).mono_left hContr_rng
  have hContr_Z : Disjoint (range D_contr.disc.framing) Z_avoid :=
    (Disjoint.union_left
      (Disjoint.union_left (disjoint_compl_left.mono_left (hP2_sub.trans (sdiff_subset.trans inter_subset_right)))
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact hKA_full_Z.mono_left hKA'_rng))
      (disjoint_compl_left.mono_left (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans inter_subset_right))))).mono_left
      hContr_rng
  have hContr_self : Disjoint (range D_contr.disc.framing) (range D_self.disc.core) :=
    (Disjoint.union_left
      (Disjoint.union_left hP2_disj_self
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact hKA_full_self.mono_left hKA'_rng))
      (disjoint_sdiff_left.mono_left sdiff_subset)).mono_left hContr_rng
  -- Thin `D_merid0` off `K_cin` (compact interior of `D_contr`), then off `range D_self.disc.core` on `{2/3 ≤ ‖p.1‖}`!
  let r_cut : ℝ := max (1 / 2) r_col
  have hr_cut_lt : r_cut < 1 := max_lt (by norm_num) hr_col
  let K_cin : Set M := D_contr.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
  have hKcin_closed : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_contr.disc.framing.continuous).isClosed
  have hKcin_sub_open : K_cin ⊆ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    fun _ ⟨p, hp, hEq⟩ => ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hr_cut_lt), hEq⟩
  have hContrOpen_disj_M0core : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range D_merid0.disc.core) := by
    refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left hContr_open
    · rw [Set.disjoint_left]
      rintro x ⟨hxP2, hxNb⟩ ⟨u, rfl⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hxP2
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact hxNb ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
    · exact disjoint_iUnion_left.mpr fun j => by
        rw [(hCA_eq j).2.1]
        exact disjoint_compl_left.mono_left ((image_subset_range _ _).trans hKA'_M0)
    · exact disjoint_sdiff_left
  obtain ⟨D_merid1, hM1_inj, hM1_rng, hM1_open, hM1_core, hM1_coreMap, hM1_disj_Kcin0⟩ :=
    crossShell_thinNormal_avoid_closed_annulus D_merid0 hM0_inj 0 zero_lt_one K_cin hKcin_closed
      (fun u _ hK => Set.disjoint_left.mp hContrOpen_disj_M0core (hKcin_sub_open hK) ⟨u, rfl⟩)
      (D_contr.open_disj_bdy.symm.mono_right hKcin_sub_open)
  have hM1_disj_Kcin : Disjoint (range D_merid1.disc.framing) K_cin :=
    hM1_disj_Kcin0.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p, norm_nonneg _, rfl⟩)
  obtain ⟨u_hit, hu_open, hu_iff, _hu_tr, hu_sign⟩ := hHit0
  obtain ⟨D_merid, hM_inj, hM_rng1, hM_open1, hM_core1, hM_coreMap1, hM_col_self⟩ :=
    crossShell_thinNormal_avoid_closed_annulus D_merid1 hM1_inj (2 / 3) (by norm_num)
      (range D_self.disc.core) hSelf_core_closed
      (fun u hu ⟨uS, huS⟩ => by
        rw [hM1_core] at huS
        have hq0 := ((hu_iff uS u).mp huS).2
        have h0 : (u : Euc2) = 0 := congrArg Subtype.val hq0
        rw [h0, norm_zero] at hu; norm_num at hu)
      (hP2_disj_self.mono_left P₂.toThickened.bdry_subset)
  have hM_rng : range D_merid.disc.framing ⊆ range D_merid0.disc.framing := hM_rng1.trans hM1_rng
  have hM_open : D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hM_open1.trans hM1_open
  have hM_core : ∀ u, D_merid.disc.core u = D_merid0.disc.core u := fun u => (hM_core1 u).trans (hM1_core u)
  have hM_coreMap : discCoreMap4D D_merid.disc = discCoreMap4D D_merid0.disc :=
    hM_coreMap1.trans hM1_coreMap
  have hContr_disj_M_open : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ hxM
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
    · exact Set.disjoint_left.mp (hM1_disj_Kcin.mono_left hM_rng1) (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
    · have hp_gt : r_cut < ‖(p.1 : Euc2)‖ := lt_of_not_ge hpr
      have hEqP2 : D_contr.disc.framing p = P₂.baseMap (handleToEuc4 p) :=
        hContr_col p ((le_max_right _ _).trans hp_gt.le)
      have hp_punc : p ∈ puncturedDiscBase P₂.toThickened.genus P₂.genus_pos := by
        intro j; by_contra hlt
        have hlt14 := punctureBall_norm_lt_quarter P₂.genus_pos j (le_of_not_ge hlt)
        have hge12 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp_gt.le
        linarith
      have hMemP2 : D_contr.disc.framing p ∈ P₂.toThickened.thickening := by
        rw [hEqP2, P₂.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hM0_disj_P2 (hM_open hxM) hMemP2
  refine ⟨b_merid, P₂, D_merid, D_contr, V_seam,
    hM_rng.trans (hM0_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left))),
    fun l => (hVext_sdiff_body l).mono_left (hM_rng.trans hM0_sub),
    disjoint_compl_left.mono_left (hM_rng.trans (hM0_sub.trans (sdiff_subset.trans inter_subset_right))),
    hM_inj, hM_col_self,
    hContr_U, hContr_body, hContr_Z, hContr_self, hContr_disj_M_open,
    hVseam_open,
    fun _ hx => ⟨hP2_sub (P₂.toThickened.bdry_subset hx),
      fun hS => Set.disjoint_left.mp hP2_disj_self (P₂.toThickened.bdry_subset hx) hS⟩,
    sdiff_subset.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_left)),
    fun l => (hVext_sdiff_body l).mono_left sdiff_subset,
    disjoint_compl_left.mono_left (sdiff_subset.trans (sdiff_subset.trans inter_subset_right)),
    disjoint_sdiff_left,
    ⟨u_hit, hu_open,
      fun u q => (Iff.of_eq (congrArg (D_self.disc.core u = ·) (hM_core q))).trans (hu_iff u q),
      by
        have hEqSign : manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc)
            (discCoreMap4D D_merid.disc) u_hit.1 0 =
            manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc)
              (discCoreMap4D D_merid0.disc) u_hit.1 0 :=
          congrArg (fun f => manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) f u_hit.1 0)
            hM_coreMap
        intro h0
        have h1 : manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc)
            (discCoreMap4D D_merid0.disc) u_hit.1 0 = 0 := hEqSign.symm.trans h0
        have hs := hu_sign P.orient
        rw [h1] at hs; simp at hs⟩,
    hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩

/-- **Unconditional V3 Cross-Grope Balanced Single-Crossing Elimination
(`swarm_crossShell_v3_eliminate_single_crossing_balanced_ST`)**:
Eliminates ANY simple transverse crossing `(y_D, x_start)` between a balanced smooth cap
`D : SmoothCap4D b_D` (from another grope `l ≠ k`, avoiding `range D_dual.disc.framing` and
`torus(k, i.1, h)`) and a collar-standardized cap `D_self` of `G_W k`, inside the open
working room `U_room := (U_amb \ AllBodies) ∪ U_D_open`:
- modifies `D` strictly inside `U_amb \ (AllBodies ∪ C_avoid)` (even when `D` is a neighbor
  cap whose open interior `U_D_open` extends outside `U_amb`!),
- preserves an exact outer collar `R_col ≤ ‖p.1‖`,
- preserves `cap_sign`, `cap_finite`, `cap_no_triple`, AND exact algebraic balance
  `discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D.disc`,
- eliminates `y_D` with **ZERO** new crossings against `D_self`, strictly reducing the finite
  crossing count `{x : ClosedD2 | D_out.disc.core x ∈ range D_self.disc.core}`, and preserves
  local core-map germs `discCoreMap4D D_out.disc =ᶠ[𝓝 x.1] discCoreMap4D D.disc` and simplicity
  on every remaining crossing `x`! -/
theorem swarm_crossShell_v3_eliminate_single_crossing_balanced_ST
    (hNlf : LocallyFinite N₀)
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (crossShellCapDualIndex (G_W k) i)))
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hSelf_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p =
        (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
          (extBasisModel4D (crossShellCapSide (G_W k) i) (collarLinMap Λ_s (handleToEuc4 p))))
    (hDual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p =
        (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i)
          (extBasisModel4D (!(crossShellCapSide (G_W k) i)) (collarLinMap Λ_d (handleToEuc4 p))))
    (hSelf_disj_dual : Disjoint (range D_self.disc.framing) (range D_dual.disc.framing))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    {b_D : FramedDiskBoundary M OG.obstacleW}
    (D : SmoothCap4D b_D)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    (hD_disj_tor : Disjoint (range D.disc.framing)
      ((height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) '' modelPuncturedTorus4D))
    (hD_disj_dual : Disjoint (range D.disc.framing) (range D_dual.disc.framing))
    (hbD_disj_self : Disjoint (range b_D.map) (range D_self.disc.core))
    (hCross_fin : {u : ClosedD2 | D_self.disc.core u ∈ range D.disc.core}.Finite)
    (hCrossD_fin : {x : ClosedD2 | D.disc.core x ∈ range D_self.disc.core}.Finite)
    {y_D x_start : Euc 2} (hy_D : y_D ∈ OpenD2) (hx_start : x_start ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D D_self.disc x_start)
    (hDF_transv : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D_self.disc)
      y_D x_start ≠ 0)
    (hD_yD_simple : ∀ x : ClosedD2, (x : Euc2) ≠ y_D →
      D.disc.core x ≠ D.disc.core ⟨y_D, ball_subset_closedBall hy_D⟩)
    (hSelf_xs_simple : ∀ u : ClosedD2, (u : Euc2) ≠ x_start →
      D_self.disc.core u ≠ D_self.disc.core ⟨x_start, ball_subset_closedBall hx_start⟩)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : crossShellExtCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (U_D_open : Set M) (hUD_open : IsOpen U_D_open)
    (hD_open_UD : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_D_open)
    (C_avoid : Set M) (hC_cpt : IsCompact C_avoid)
    (hC_disj_tor : Disjoint C_avoid
      ((height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) '' modelPuncturedTorus4D))
    (hC_disj_dual : Disjoint C_avoid (range D_dual.disc.framing))
    (hC_disj_selfOpen : Disjoint (D_self.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) C_avoid)
    {ρ_max : ℝ} (hρ_max : 0 < ρ_max) :
    ∃ D_out : SmoothCap4D b_D,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (U_amb \ ⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∪ U_D_open ∧
      range D_out.disc.framing ⊆
        range D.disc.framing ∪
          ((U_amb \ ⋃ l, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) \ C_avoid) ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D_out.disc.framing p = D.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D.disc ∧
      (∀ x : ClosedD2, D_out.disc.core x ∈ range D_self.disc.core →
        D.disc.core x ∈ range D_self.disc.core ∧ (x : Euc2) ≠ y_D) ∧
      (∃ hFin' : {x : ClosedD2 | D_out.disc.core x ∈ range D_self.disc.core}.Finite,
        hFin'.toFinset.card < hCrossD_fin.toFinset.card) ∧
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ_max ∧
        (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D_out.disc.core x = D.disc.core x) ∧
        (∀ x : ClosedD2, (x : Euc 2) ∈ OpenD2 → ρ₀ < ‖(x : Euc 2) - y_D‖ →
          discCoreMap4D D_out.disc =ᶠ[𝓝 x.1] discCoreMap4D D.disc) ∧
        (∀ x w : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → x ≠ w →
          D_out.disc.core x = D_out.disc.core w → D.disc.core x = D.disc.core w)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let AllBodies : Set M := ⋃ l : OG.κ, (G_W l).toEmbeddedCappedGrope4D.bodyCarrier
  have hAllBodies_closed : IsClosed AllBodies :=
    (hNlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
      (hGW_sub l)).isClosed_iUnion fun l => (G_W l).isCompact_bodyCarrier_v2.isClosed
  let U_clean : Set M := U_amb \ AllBodies
  have hUclean_open : IsOpen U_clean := hUamb_open.sdiff hAllBodies_closed
  -- Punctures `Z ⊂ OpenD2` on `D_self`: all self-DPs of `D_self` plus all other `D`-crossings!
  let Z_self : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}
  let Z_cross : Set (Euc 2) := ((fun u : ClosedD2 => (u : Euc 2)) ''
    {u : ClosedD2 | D_self.disc.core u ∈ range D.disc.core}) \ {x_start}
  let Z : Set (Euc 2) := Z_self ∪ Z_cross
  have hZ_fin : Z.Finite := (hSelf_fin.image _).union ((hCross_fin.image _).sdiff)
  have hxs_not_Z : x_start ∉ Z := by
    rintro (⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩ | ⟨_, hne⟩)
    · exact hSelf_xs_simple c (fun h => hac (Subtype.ext h.symm)) hEq.symm
    · exact hne rfl
  have hZ_in_open : ∀ u ∈ Z, u ∈ OpenD2 := by
    rintro u (⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩ | ⟨⟨a, ⟨xD, hxD⟩, rfl⟩, _⟩)
    · rw [mem_ball_zero_iff]
      by_contra hge
      have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
      have hh : D_self.zeroSheetPush a.1 = D_self.zeroSheetPush c.1 :=
        (D_self.zeroSheetPush_eq_core a).trans (hEq.trans (D_self.zeroSheetPush_eq_core c).symm)
      exact hac (Subtype.ext (D_self.zeroSheetPush_boundary_unique ha c.2 hh).symm)
    · rw [mem_ball_zero_iff]
      by_contra hge
      have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
      let q : attachingRegion := ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha⟩
      have hmem_tor : D_self.disc.core a ∈
          (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) '' modelPuncturedTorus4D := by
        have hb : D_self.disc.core a = (height2CapBoundary (G_W k) i).map q :=
          D_self.disc.agrees_boundary q
        rw [hb]
        rcases i with ⟨br, s⟩
        cases s with
        | inl l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l ⟨q, rfl⟩).1
        | inr l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l ⟨q, rfl⟩).1
      exact Set.disjoint_left.mp hD_disj_tor (D.disc.range_core_subset ⟨xD, hxD⟩) hmem_tor
  let F_bad : Set M := discCoreMap4D D_self.disc '' (insert x_start Z)
  have hFbad_closed : IsClosed F_bad := ((hZ_fin.insert x_start).image _).isClosed
  have hFbad_disj_tor : Disjoint F_bad
      ((height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ htor
    have huO : u ∈ OpenD2 := by rcases hu with rfl | huZ; exact hx_start; exact hZ_in_open u huZ
    have hTorSubB : (height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) ''
        modelPuncturedTorus4D ⊆ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier := by
      refine subset_trans ?_ (sepHeight2_branch_subset_body (G_W k) i.1)
      rw [(height2BranchStage (G_W k) i.1).thickening_eq]
      exact (subset_iUnion (fun t => (height2BranchStage (G_W k) i.1).torusMap t '' modelPuncturedTorus4D)
        (crossShellCapHandle (G_W k) i)).trans subset_union_right
    have hm : discCoreMap4D D_self.disc u ∈
        D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨(⟨u, ball_subset_closedBall huO⟩, ⟨0, mem_closedBall_self zero_le_one⟩), huO,
        (D_self.disc.extMap_eq _).symm⟩
    exact Set.disjoint_left.mp (hSelf_body k) hm (hTorSubB htor)
  have hFbad_disj_dual : Disjoint F_bad (range D_dual.disc.framing) := by
    refine hSelf_disj_dual.mono_left ?_
    rintro _ ⟨u, hu, rfl⟩
    have huO : u ∈ OpenD2 := by rcases hu with rfl | huZ; exact hx_start; exact hZ_in_open u huZ
    exact D_self.disc.range_core_subset
      ⟨⟨u, ball_subset_closedBall huO⟩, crossShell_core_eq_map D_self.disc _⟩
  let Z_avoid : Set M := (C_avoid ∪ range D.disc.framing) ∪ F_bad
  have hZavoid_closed : IsClosed Z_avoid :=
    (hC_cpt.isClosed.union (isCompact_range D.disc.framing.continuous).isClosed).union hFbad_closed
  have hZavoid_tor : Disjoint Z_avoid
      ((height2BranchStage (G_W k) i.1).torusMap (crossShellCapHandle (G_W k) i) '' modelPuncturedTorus4D) :=
    (hC_disj_tor.union_left hD_disj_tor).union_left hFbad_disj_tor
  have hZavoid_dual : Disjoint Z_avoid (range D_dual.disc.framing) :=
    (hC_disj_dual.union_left hD_disj_dual).union_left hFbad_disj_dual
  obtain ⟨b_merid, _P₂, D_merid, D_contr, V_seam,
      hM_U, hM_body, hM_Z, hM_inj, hM_col_self,
      hC_U, hC_body, hC_Z, hC_self, hC_disj_M,
      hVseam_open, hVseam_bdy, hVseam_U, hVseam_body, hVseam_Z, hVseam_self,
      ⟨u_hit, hu_open, hu_iff, hu_sign⟩,
      hC_transv, hC_fin, hC_nt, hC_bal⟩ :=
    swarm_crossShell_v3_selfDisjoint_dualContraction_ST k i D_self D_dual
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1 hSelf_col hDual_col hSelf_disj_dual
      hSelf_body hDual_body hDual_sign hDual_fin hDual_nt
      U_amb hUamb_open hUamb_core hUamb_K hUamb_foreign hDual_open_U
      Z_avoid hZavoid_closed hZavoid_tor hZavoid_dual
  have hu_not_Fbad : discCoreMap4D D_self.disc u_hit.1 ∉ F_bad := by
    intro hmem
    have hm : D_merid.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ F_bad := by
      have heq := ((hu_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩).symm
      rw [heq, crossShell_core_eq_map]; exact hmem
    exact Set.disjoint_left.mp hM_Z (D_merid.disc.range_core_subset ⟨_, rfl⟩) (Or.inr hm)
  have hx_ne : x_start ≠ u_hit.1 := fun h => hu_not_Fbad ⟨x_start, mem_insert _ _, h ▸ rfl⟩
  have hxe_not_Z : u_hit.1 ∉ Z := fun h => hu_not_Fbad ⟨u_hit.1, mem_insert_of_mem _ h, rfl⟩
  have hFarc_in_clean : discCoreMap4D D_self.disc '' (OpenD2 \ Z) ⊆ U_clean := by
    rintro _ ⟨u, ⟨huO, _⟩, rfl⟩
    have hm : discCoreMap4D D_self.disc u ∈
        D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      ⟨(⟨u, ball_subset_closedBall huO⟩, ⟨0, mem_closedBall_self zero_le_one⟩), huO,
        (D_self.disc.extMap_eq _).symm⟩
    refine ⟨hSelf_open_U hm, fun hB => ?_⟩
    rcases mem_iUnion.mp hB with ⟨l, hl⟩
    exact Set.disjoint_left.mp (hSelf_body l) hm hl
  have hM_clean : range D_merid.disc.framing ⊆ U_clean := fun x hx =>
    ⟨hM_U hx, fun hB => by rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Set.disjoint_left.mp (hM_body l) hx hl⟩
  have hC_clean : range D_contr.disc.framing ⊆ U_clean := fun x hx =>
    ⟨hC_U hx, fun hB => by rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Set.disjoint_left.mp (hC_body l) hx hl⟩
  have hVseam_clean : V_seam ⊆ U_clean := fun x hx =>
    ⟨hVseam_U hx, fun hB => by rcases mem_iUnion.mp hB with ⟨l, hl⟩; exact Set.disjoint_left.mp (hVseam_body l) hx hl⟩
  let U_room : Set M := U_clean ∪ U_D_open
  have hUroom_open : IsOpen U_room := hUclean_open.union hUD_open
  have hF_arc_sub_range : discCoreMap4D D_self.disc '' (OpenD2 \ Z) ⊆ range D_self.disc.core := by
    rintro _ ⟨u, ⟨huO, _⟩, rfl⟩
    exact ⟨⟨u, ball_subset_closedBall huO⟩, crossShell_core_eq_map D_self.disc _⟩
  have hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2,
      D_self.disc.core x₂ = discCoreMap4D D_self.disc x₁ → x₂.1 = x₁ := by
    intro x₁ ⟨hx1O, hx1Z⟩ x₂ hEq
    by_contra hne
    have hneS : (⟨x₁, ball_subset_closedBall hx1O⟩ : ClosedD2) ≠ x₂ :=
      fun h => hne (congrArg Subtype.val h).symm
    have hEq' : D_self.disc.core ⟨x₁, ball_subset_closedBall hx1O⟩ = D_self.disc.core x₂ := by
      rw [crossShell_core_eq_map]; exact hEq.symm
    exact hx1Z (Or.inl ⟨(⟨x₁, ball_subset_closedBall hx1O⟩, x₂), ⟨hneS, hEq'⟩, rfl⟩)
  have hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D D_self.disc x₁ = discCoreMap4D D_self.disc x₂ → x₁ = x₂ := by
    intro x₁ x₂ h1 h2 hEq
    have hc : D_self.disc.core ⟨x₂, ball_subset_closedBall h2.1⟩ = discCoreMap4D D_self.disc x₁ := by
      rw [crossShell_core_eq_map]; exact hEq.symm
    exact (hF_no_self x₁ h1 ⟨x₂, ball_subset_closedBall h2.1⟩ hc).symm
  have hD_avoid_arc : ∀ x : ClosedD2,
      D.disc.core x ∈ discCoreMap4D D_self.disc '' (OpenD2 \ Z) → x.1 = y_D := by
    rintro x ⟨u, ⟨huO, huZ⟩, hEq⟩
    have hu_eq_xs : u = x_start := by
      by_contra hne
      exact huZ (Or.inr ⟨⟨⟨u, ball_subset_closedBall huO⟩, ⟨x, by
        rw [crossShell_core_eq_map D_self.disc]; exact hEq.symm⟩, rfl⟩, hne⟩)
    subst hu_eq_xs
    by_contra hxne
    have hEqD : D.disc.core x = D.disc.core ⟨y_D, ball_subset_closedBall hy_D⟩ := by
      rw [← hEq, crossShell_core_eq_map, hDF_eq]
    exact hD_yD_simple x hxne hEqD
  have hM_only_all : ∀ w u : ClosedD2, D_merid.disc.core w = D_self.disc.core u → (w : Euc2) = 0 :=
    fun w u hEq => congrArg Subtype.val ((hu_iff u w).mp hEq.symm).2
  have hM_only : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D D_self.disc '' (OpenD2 \ Z) → w.1 = 0 := by
    rintro w ⟨u, ⟨huO, _⟩, hEq⟩
    exact hM_only_all w ⟨u, ball_subset_closedBall huO⟩
      (hEq.symm.trans (crossShell_core_eq_map D_self.disc ⟨u, ball_subset_closedBall huO⟩).symm)
  have hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D D_self.disc u_hit.1 := by
    rw [← crossShell_core_eq_map D_merid.disc ⟨0, mem_closedBall_self zero_le_one⟩,
      ← crossShell_core_eq_map D_self.disc u_hit]
    exact ((hu_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩).symm
  have hD_sub_Z : range D.disc.framing ⊆ Z_avoid := subset_union_right.trans subset_union_left
  have hC_sub_Z : C_avoid ⊆ Z_avoid := subset_union_left.trans subset_union_left
  obtain ⟨D_out, hOut_open, hOut_rng, hOut_col, hOut_sign, hOut_fin, hOut_nt, hOut_bal,
      hOut_elim, hOut_rad⟩ :=
    swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST P.orient
      D_self.disc D_self.bij_fderiv D hD_sign hD_fin hD_nt D_merid hM_inj D_contr hC_disj_M
      hC_transv hC_fin hC_nt hC_bal hx_start hu_open hx_ne hZ_fin hxs_not_Z hxe_not_Z hy_D
      hDF_eq hDF_transv hMF_eq hu_sign hF_arc_inj hF_no_self hD_avoid_arc hD_yD_simple
      hM_only hM_only_all (hM_col_self.mono_right hF_arc_sub_range) hM_col_self
      ((hC_self.mono_left D_contr.disc.range_core_subset).mono_right hF_arc_sub_range)
      V_seam hVseam_open hVseam_bdy (hUamb_K.mono_left hVseam_U)
      ((hVseam_self.mono_left hVseam_bdy).mono_right hF_arc_sub_range) hVseam_self
      ((hC_Z.mono_right hD_sub_Z).symm.mono D.disc.range_core_subset D_contr.disc.range_core_subset)
      ((hM_Z.mono_right hD_sub_Z).symm.mono_left D.disc.range_core_subset)
      ((hVseam_Z.mono_right hD_sub_Z).symm.mono_left D.disc.range_core_subset)
      ((hC_Z.mono_right hD_sub_Z).symm.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, D.disc.agrees_boundary q⟩))
      ((hM_Z.mono_right hD_sub_Z).symm.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, D.disc.agrees_boundary q⟩))
      ((hVseam_Z.mono_right hD_sub_Z).symm.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, D.disc.agrees_boundary q⟩))
      (hbD_disj_self.mono_right hF_arc_sub_range)
      (hC_cpt.union ((isCompact_range D_self.disc.framing.continuous).diff hUclean_open))
      (Disjoint.union_right
        (hC_disj_selfOpen.mono_left (by
          rintro _ ⟨u, ⟨huO, _⟩, rfl⟩
          exact ⟨⟨u, ball_subset_closedBall huO⟩, huO,
            crossShell_core_eq_map D_self.disc ⟨u, ball_subset_closedBall huO⟩⟩))
        (Set.disjoint_left.mpr fun _ hx hnot => hnot.2 (hFarc_in_clean hx)))
      (Disjoint.union_right
        ((hVseam_Z.mono_left hVseam_bdy).mono_right hC_sub_Z)
        (Set.disjoint_left.mpr fun _ hx hnot => hnot.2 (hVseam_clean (hVseam_bdy hx))))
      hUroom_open (hD_open_UD.trans subset_union_right)
      (hC_clean.trans subset_union_left) (hM_clean.trans subset_union_left)
      (hVseam_clean.trans subset_union_left) (hFarc_in_clean.trans subset_union_left)
      hρ_max
  have hElim' : ∀ x : ClosedD2, D_out.disc.core x ∈ range D_self.disc.core →
      D.disc.core x ∈ range D_self.disc.core ∧ (x : Euc2) ≠ y_D := fun x hxF =>
    hOut_elim x hxF fun hxC =>
      Set.disjoint_left.mp hC_self (D_contr.disc.range_core_subset hxC) hxF
  have hFin' : {x : ClosedD2 | D_out.disc.core x ∈ range D_self.disc.core}.Finite :=
    hCrossD_fin.subset fun x hx => (hElim' x hx).1
  have hCard_lt : hFin'.toFinset.card < hCrossD_fin.toFinset.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      exact hCrossD_fin.mem_toFinset.mpr (hElim' x (hFin'.mem_toFinset.mp hx)).1
    · intro hEq
      let yS : ClosedD2 := ⟨y_D, ball_subset_closedBall hy_D⟩
      have hy_in : yS ∈ hCrossD_fin.toFinset := hCrossD_fin.mem_toFinset.mpr
        ⟨⟨x_start, ball_subset_closedBall hx_start⟩, by
          rw [crossShell_core_eq_map, crossShell_core_eq_map]; exact hDF_eq.symm⟩
      rw [← hEq] at hy_in
      exact (hElim' yS (hFin'.mem_toFinset.mp hy_in)).2 rfl
  have hRng' : range D_out.disc.framing ⊆ range D.disc.framing ∪ (U_clean \ C_avoid) := by
    refine hOut_rng.trans (union_subset (union_subset (union_subset subset_union_left ?_) ?_) ?_)
    · exact fun x hx => Or.inr ⟨hC_clean hx,
        fun hC => Set.disjoint_left.mp hC_Z hx (hC_sub_Z hC)⟩
    · exact fun x hx => Or.inr ⟨hM_clean hx,
        fun hC => Set.disjoint_left.mp hM_Z hx (hC_sub_Z hC)⟩
    · rintro x ⟨hxFV, _, hxNotCext⟩
      have hxNotC : x ∉ C_avoid := fun hC => hxNotCext (Or.inl hC)
      rcases hxFV with hxF | hxV
      · refine Or.inr ⟨?_, hxNotC⟩
        by_contra hxNC
        exact hxNotCext (Or.inr ⟨hxF, hxNC⟩)
      · exact Or.inr ⟨hVseam_clean hxV, hxNotC⟩
  exact ⟨D_out, hOut_open, hRng', hOut_col, hOut_sign, hOut_fin, hOut_nt, hOut_bal,
    hElim', ⟨hFin', hCard_lt⟩, hOut_rad⟩

end V3ExteriorElim

/-! ## Part 3 — Unconditional Iterated Balanced Multi-Crossing Elimination -/

section IteratedElim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Clean exterior dual contraction oracle for eliminating crossings of a smooth cap `D`
against a fixed target `F : SmoothCap4D b_F` inside an open room `U_room` while avoiding
compact obstacles `C_avoid` and keeping `D_contr` disjoint from `range F.disc.core`. -/
def CrossShellCleanDualOracle
    (orient : SmoothOrientation4D M) {K : Set M} {b_F : FramedDiskBoundary M K}
    (F : SmoothCap4D b_F) (U_room : Set M) (Z_avoid : Set M) : Prop :=
  ∃ (b_merid : FramedDiskBoundary M K) (D_merid D_contr : SmoothCap4D b_merid) (V_seam : Set M),
    range D_merid.disc.framing ⊆ U_room ∧
    Disjoint (range D_merid.disc.framing) Z_avoid ∧
    Function.Injective D_merid.disc.framing ∧
    Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (range F.disc.core) ∧
    range D_contr.disc.framing ⊆ U_room ∧
    Disjoint (range D_contr.disc.framing) Z_avoid ∧
    Disjoint (range D_contr.disc.framing) (range F.disc.core) ∧
    Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
    IsOpen V_seam ∧ range b_merid.map ⊆ V_seam ∧ V_seam ⊆ U_room ∧ Disjoint V_seam K ∧
    Disjoint V_seam Z_avoid ∧ Disjoint V_seam (range F.disc.core) ∧
    (∃ u_hit : ClosedD2, (u_hit : Euc2) ∈ OpenD2 ∧
      (∀ u q : ClosedD2, F.disc.core u = D_merid.disc.core q ↔
        u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
      manifoldTransverseSign4D orient (discCoreMap4D F.disc) (discCoreMap4D D_merid.disc)
        u_hit.1 0 ≠ 0) ∧
    (∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0) ∧
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite ∧
    (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z) ∧
    discSelfInterSignSum orient D_contr.disc = 0

/-- **Unconditional Iterated Balanced Multi-Crossing Elimination
(`swarm_crossShell_eliminate_all_crossings_balanced_ST`)**:
By strong induction on the finite crossing cardinality `N = card {x | D.disc.core x ∈ range F.disc.core}`,
eliminates **EVERY** transverse crossing between `D` and `F` inside `U_room`, preserving:
- `U_room` confinement of the open interior,
- `C_avoid` clearance on the full framing (`range D_sep ⊆ range D ∪ (U_room \ C_avoid)`),
- exact outer collar agreement (`∃ R_col < 1, ∀ p, R_col ≤ ‖p.1‖ → D_sep p = D p`),
- `cap_sign`, `cap_finite`, `cap_no_triple`, AND exact algebraic balance
  `discSelfInterSignSum orient D_sep.disc = discSelfInterSignSum orient D.disc`,
- full core disjointness **`Disjoint (range D_sep.disc.core) (range F.disc.core)`**! -/
theorem swarm_crossShell_eliminate_all_crossings_balanced_ST
    (orient : SmoothOrientation4D M) {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : SmoothCap4D b_F)
    (hF_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ F.disc.core p.1 = F.disc.core p.2}.Finite)
    {U_room C_avoid : Set M} (hU_open : IsOpen U_room) (hC_cpt : IsCompact C_avoid)
    (hF_open_U : F.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ U_room)
    (hC_disj_Fopen : Disjoint (F.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) C_avoid)
    (hbD_disj_F : Disjoint (range b_D.map) (range F.disc.core))
    (hbF_disj_U : Disjoint (range b_F.map) U_room)
    (hbF_disj_bD : Disjoint (range b_F.map) (range b_D.map))
    (hC_disj_bF : Disjoint C_avoid (range b_F.map))
    (hOracle : ∀ Z : Set M, IsClosed Z → Disjoint Z (range b_F.map) →
      CrossShellCleanDualOracle orient F U_room Z)
    (D : SmoothCap4D b_D)
    (hD_open_U : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    (hCross_fin : {x : ClosedD2 | D.disc.core x ∈ range F.disc.core}.Finite)
    (hCrossF_fin : {u : ClosedD2 | F.disc.core u ∈ range D.disc.core}.Finite)
    (hCross_transv : ∀ x u : ClosedD2, D.disc.core x = F.disc.core u →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F.disc) x.1 u.1 ≠ 0)
    (hCross_Dsimple : ∀ x u : ClosedD2, D.disc.core x = F.disc.core u →
      ∀ w : ClosedD2, w ≠ x → D.disc.core w ≠ D.disc.core x)
    (hCross_Fsimple : ∀ x u : ClosedD2, D.disc.core x = F.disc.core u →
      ∀ v : ClosedD2, v ≠ u → F.disc.core v ≠ F.disc.core u) :
    ∃ D_sep : SmoothCap4D b_D,
      Disjoint (range D_sep.disc.core) (range F.disc.core) ∧
      D_sep.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_sep.disc.framing ⊆ range D.disc.framing ∪ (U_room \ C_avoid) ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D_sep.disc.framing p = D.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_sep.disc.core x = D_sep.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_sep.disc) (discCoreMap4D D_sep.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_sep.disc.core p.1 = D_sep.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_sep.disc.core x = D_sep.disc.core y → D_sep.disc.core x ≠ D_sep.disc.core z) ∧
      discSelfInterSignSum orient D_sep.disc = discSelfInterSignSum orient D.disc := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- Helper: any crossing `(x, u)` lies in `OpenD2 × OpenD2`!
  have hCross_in_open : ∀ (C : SmoothCap4D b_D),
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room →
      ∀ x u : ClosedD2, C.disc.core x = F.disc.core u →
        (x : Euc2) ∈ OpenD2 ∧ (u : Euc2) ∈ OpenD2 := by
    intro C hC_U x u hEq
    have hxO : (x : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]; by_contra hge
      have hx1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (le_of_not_gt hge)
      let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      exact Set.disjoint_left.mp hbD_disj_F ⟨q, (C.disc.agrees_boundary q).symm⟩ ⟨u, hEq.symm⟩
    have huO : (u : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]; by_contra hge
      have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hge)
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp hbF_disj_U ⟨q, (F.disc.agrees_boundary q).symm⟩
        (hC_U ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxO, hEq⟩)
    exact ⟨hxO, huO⟩
  have hMain : ∀ n : ℕ, ∀ (C : SmoothCap4D b_D)
      (hC_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
      (hC_sign : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0)
      (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
      (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z)
      (hCr : {x : ClosedD2 | C.disc.core x ∈ range F.disc.core}.Finite)
      (hCrF : {u : ClosedD2 | F.disc.core u ∈ range C.disc.core}.Finite)
      (hTr : ∀ x u : ClosedD2, C.disc.core x = F.disc.core u →
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D F.disc) x.1 u.1 ≠ 0)
      (hDs : ∀ x u : ClosedD2, C.disc.core x = F.disc.core u →
        ∀ w : ClosedD2, w ≠ x → C.disc.core w ≠ C.disc.core x)
      (hFs : ∀ x u : ClosedD2, C.disc.core x = F.disc.core u →
        ∀ v : ClosedD2, v ≠ u → F.disc.core v ≠ F.disc.core u)
      (hCard : hCr.toFinset.card ≤ n),
      ∃ C_sep : SmoothCap4D b_D,
        Disjoint (range C_sep.disc.core) (range F.disc.core) ∧
        C_sep.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        range C_sep.disc.framing ⊆ range C.disc.framing ∪ (U_room \ C_avoid) ∧
        (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
          C_sep.disc.framing p = C.disc.framing p) ∧
        (∀ x y : ClosedD2, x ≠ y → C_sep.disc.core x = C_sep.disc.core y →
          manifoldTransverseSign4D orient (discCoreMap4D C_sep.disc) (discCoreMap4D C_sep.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_sep.disc.core p.1 = C_sep.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          C_sep.disc.core x = C_sep.disc.core y → C_sep.disc.core x ≠ C_sep.disc.core z) ∧
        discSelfInterSignSum orient C_sep.disc = discSelfInterSignSum orient C.disc := by
    intro n
    induction n with
    | zero =>
      intro C hC_U hC_sign hC_fin hC_nt hCr _ _ _ _ hCard
      have hEmpty : hCr.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hCard)
      refine ⟨C, ?_, hC_U, subset_union_left, ⟨1 / 2, by norm_num, fun _ _ => rfl⟩,
        hC_sign, hC_fin, hC_nt, rfl⟩
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ hxF
      have hm : x ∈ hCr.toFinset := hCr.mem_toFinset.mpr hxF
      rw [hEmpty] at hm; exact Finset.notMem_empty _ hm
    | succ n ih =>
      intro C hC_U hC_sign hC_fin hC_nt hCr hCrF hTr hDs hFs hCard
      rcases hCr.toFinset.eq_empty_or_nonempty with hEmp | ⟨yS, hyS⟩
      · exact ih C hC_U hC_sign hC_fin hC_nt hCr hCrF hTr hDs hFs (by rw [hEmp]; simp)
      · rcases hCr.mem_toFinset.mp hyS with ⟨xS, hxS_eq⟩
        obtain ⟨hyO, hxO⟩ := hCross_in_open C hC_U yS xS hxS_eq.symm
        -- Pick `ρ_max > 0` keeping `yS` strictly separated from all other crossings of `C` with `F`!
        let S_other : Set (Euc 2) := (fun w : ClosedD2 => (w : Euc 2)) ''
          ({w : ClosedD2 | C.disc.core w ∈ range F.disc.core} \ {yS})
        have hSother_fin : S_other.Finite := (hCr.sdiff).image _
        have hy_not_Sother : yS.1 ∉ S_other := by
          rintro ⟨w, ⟨_, hne⟩, hw⟩; exact hne (Subtype.ext hw)
        obtain ⟨r_sep, hr_sep_pos, hr_sep_sub⟩ :=
          Metric.isOpen_iff.mp hSother_fin.isClosed.isOpen_compl yS.1 hy_not_Sother
        let ρ_max : ℝ := r_sep / 2
        have hρ_max_pos : 0 < ρ_max := by positivity
        -- Build puncture set `Z` on `F`
        let Z_self : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ F.disc.core p.1 = F.disc.core p.2}
        let Z_cross : Set (Euc 2) := ((fun u : ClosedD2 => (u : Euc 2)) ''
          {u : ClosedD2 | F.disc.core u ∈ range C.disc.core}) \ {xS.1}
        let Z : Set (Euc 2) := Z_self ∪ Z_cross
        have hZ_fin : Z.Finite := (hF_fin.image _).union ((hCrF.image _).sdiff)
        have hxs_not_Z : xS.1 ∉ Z := by
          rintro (⟨⟨a, c⟩, ⟨hac, hEq⟩, ha⟩ | ⟨_, hne⟩)
          · have hax : a = xS := Subtype.ext ha
            subst hax
            exact hFs yS a hxS_eq.symm c hac.symm hEq.symm
          · exact hne rfl
        have hZ_open : ∀ u ∈ Z, u ∈ OpenD2 := by
          rintro u (⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩ | ⟨⟨a, ⟨w, hw⟩, rfl⟩, _⟩)
          · rw [mem_ball_zero_iff]; by_contra hge
            have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
            exact hac (Subtype.ext (F.zeroSheetPush_boundary_unique ha c.2
              ((F.zeroSheetPush_eq_core a).trans (hEq.trans (F.zeroSheetPush_eq_core c).symm))).symm)
          · exact (hCross_in_open C hC_U w a hw).2
        let F_bad : Set M := discCoreMap4D F.disc '' (insert xS.1 Z)
        have hCfr_disj_bF : Disjoint (range C.disc.framing) (range b_F.map) :=
          ((hbF_disj_U.symm.mono_left hC_U).union_left hbF_disj_bD.symm).mono_left
            (sepCap_range_subset_open_union_boundary C)
        have hFbad_disj_bF : Disjoint F_bad (range b_F.map) := by
          rw [Set.disjoint_left]
          rintro _ ⟨u, hu, rfl⟩ hmem
          have huO : u ∈ OpenD2 := by rcases hu with rfl | huZ; exact hxO; exact hZ_open u huZ
          exact Set.disjoint_left.mp F.open_disj_bdy
            ⟨(⟨u, ball_subset_closedBall huO⟩, ⟨0, mem_closedBall_self zero_le_one⟩), huO,
              (F.disc.extMap_eq _).symm⟩ hmem
        let Z_orac : Set M := (range C.disc.framing ∪ F_bad) ∪ C_avoid
        have hZorac_closed : IsClosed Z_orac :=
          ((isCompact_range C.disc.framing.continuous).isClosed.union
            ((hZ_fin.insert xS.1).image _).isClosed).union hC_cpt.isClosed
        have hZorac_disj : Disjoint Z_orac (range b_F.map) :=
          (hCfr_disj_bF.union_left hFbad_disj_bF).union_left hC_disj_bF
        obtain ⟨b_merid, D_merid, D_contr, V_seam,
            hM_U, hM_Z, hM_inj, hM_col_F,
            hCo_U, hCo_Z, hCo_F, hCo_disj_M,
            hVs_open, hVs_bdy, hVs_U, hVs_K, hVs_Z, hVs_F,
            ⟨u_hit, hu_open, hu_iff, hu_sign⟩,
            hCo_sign, hCo_fin, hCo_nt, hCo_bal⟩ :=
          hOracle Z_orac hZorac_closed hZorac_disj
        have hu_not_Fbad : discCoreMap4D F.disc u_hit.1 ∉ F_bad := by
          intro hmem
          have hm : D_merid.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ F_bad := by
            have heq := ((hu_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩).symm
            rw [heq, crossShell_core_eq_map]; exact hmem
          exact Set.disjoint_left.mp hM_Z (D_merid.disc.range_core_subset ⟨_, rfl⟩) (Or.inl (Or.inr hm))
        have hx_ne : xS.1 ≠ u_hit.1 := fun h => hu_not_Fbad ⟨xS.1, mem_insert _ _, h ▸ rfl⟩
        have hxe_not_Z : u_hit.1 ∉ Z := fun h => hu_not_Fbad ⟨u_hit.1, mem_insert_of_mem _ h, rfl⟩
        have hF_arc_sub_range : discCoreMap4D F.disc '' (OpenD2 \ Z) ⊆ range F.disc.core := by
          rintro _ ⟨u, ⟨huO, _⟩, rfl⟩
          exact ⟨⟨u, ball_subset_closedBall huO⟩, crossShell_core_eq_map F.disc _⟩
        have hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2,
            F.disc.core x₂ = discCoreMap4D F.disc x₁ → x₂.1 = x₁ := by
          intro x₁ ⟨hx1O, hx1Z⟩ x₂ hEq; by_contra hne
          have hneS : (⟨x₁, ball_subset_closedBall hx1O⟩ : ClosedD2) ≠ x₂ :=
            fun h => hne (congrArg Subtype.val h).symm
          exact hx1Z (Or.inl ⟨(⟨x₁, ball_subset_closedBall hx1O⟩, x₂),
            ⟨hneS, by rw [crossShell_core_eq_map]; exact hEq.symm⟩, rfl⟩)
        have hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
            discCoreMap4D F.disc x₁ = discCoreMap4D F.disc x₂ → x₁ = x₂ := by
          intro x₁ x₂ h1 h2 hEq
          exact (hF_no_self x₁ h1 ⟨x₂, ball_subset_closedBall h2.1⟩
            (by rw [crossShell_core_eq_map]; exact hEq.symm)).symm
        have hCF_eq : discCoreMap4D C.disc yS.1 = discCoreMap4D F.disc xS.1 := by
          rw [← crossShell_core_eq_map, ← crossShell_core_eq_map]; exact hxS_eq.symm
        have hC_avoid_arc : ∀ x : ClosedD2,
            C.disc.core x ∈ discCoreMap4D F.disc '' (OpenD2 \ Z) → x.1 = yS.1 := by
          rintro x ⟨u, ⟨huO, huZ⟩, hEq⟩
          have hu_eq : u = xS.1 := by
            by_contra hne
            exact huZ (Or.inr ⟨⟨⟨u, ball_subset_closedBall huO⟩,
              ⟨x, by rw [crossShell_core_eq_map F.disc]; exact hEq.symm⟩, rfl⟩, hne⟩)
          subst hu_eq
          by_contra hxne
          exact hDs yS xS hxS_eq.symm x (fun h => hxne (congrArg Subtype.val h))
            (by rw [← hEq, crossShell_core_eq_map, hCF_eq])
        have hM_only_all : ∀ w u : ClosedD2, D_merid.disc.core w = F.disc.core u → (w : Euc2) = 0 :=
          fun w u hEq => congrArg Subtype.val ((hu_iff u w).mp hEq.symm).2
        have hM_only : ∀ w : ClosedD2,
            D_merid.disc.core w ∈ discCoreMap4D F.disc '' (OpenD2 \ Z) → w.1 = 0 := by
          rintro w ⟨u, ⟨huO, _⟩, hEq⟩
          exact hM_only_all w ⟨u, ball_subset_closedBall huO⟩
            (hEq.symm.trans (crossShell_core_eq_map F.disc ⟨u, ball_subset_closedBall huO⟩).symm)
        have hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F.disc u_hit.1 := by
          rw [← crossShell_core_eq_map D_merid.disc ⟨0, mem_closedBall_self zero_le_one⟩,
            ← crossShell_core_eq_map F.disc u_hit]
          exact ((hu_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩).symm
        have hC_sub_Z : range C.disc.framing ⊆ Z_orac := subset_union_left.trans subset_union_left
        have hCav_sub_Z : C_avoid ⊆ Z_orac := subset_union_right
        have hFarc_sub_U : discCoreMap4D F.disc '' (OpenD2 \ Z) ⊆ U_room := by
          rintro _ ⟨u, ⟨huO, _⟩, rfl⟩
          exact hF_open_U ⟨⟨u, ball_subset_closedBall huO⟩, huO,
            crossShell_core_eq_map F.disc ⟨u, ball_subset_closedBall huO⟩⟩
        obtain ⟨C₁, hC1_open, hC1_rng, ⟨R₁, hR1_lt, hR1_col⟩, hC1_sign, hC1_fin, hC1_nt, hC1_bal,
            hC1_elim, ⟨ρ₀, hρ0_pos, hρ0_le, hZ1_eq, hZ1_nhds, hZ1_dp⟩⟩ :=
          swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST orient
            F.disc F.bij_fderiv C hC_sign hC_fin hC_nt D_merid hM_inj D_contr hCo_disj_M
            hCo_sign hCo_fin hCo_nt hCo_bal hxO hu_open hx_ne hZ_fin hxs_not_Z hxe_not_Z hyO
            hCF_eq (hTr yS xS hxS_eq.symm) hMF_eq hu_sign hF_arc_inj hF_no_self hC_avoid_arc
            (fun x hxne => hDs yS xS hxS_eq.symm x (fun h => hxne (congrArg Subtype.val h)))
            hM_only hM_only_all (hM_col_F.mono_right hF_arc_sub_range) hM_col_F
            ((hCo_F.mono_left D_contr.disc.range_core_subset).mono_right hF_arc_sub_range)
            V_seam hVs_open hVs_bdy hVs_K
            ((hVs_F.mono_left hVs_bdy).mono_right hF_arc_sub_range) hVs_F
            ((hCo_Z.mono_right hC_sub_Z).symm.mono C.disc.range_core_subset D_contr.disc.range_core_subset)
            ((hM_Z.mono_right hC_sub_Z).symm.mono_left C.disc.range_core_subset)
            ((hVs_Z.mono_right hC_sub_Z).symm.mono_left C.disc.range_core_subset)
            ((hCo_Z.mono_right hC_sub_Z).symm.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, C.disc.agrees_boundary q⟩))
            ((hM_Z.mono_right hC_sub_Z).symm.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, C.disc.agrees_boundary q⟩))
            ((hVs_Z.mono_right hC_sub_Z).symm.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, C.disc.agrees_boundary q⟩))
            (hbD_disj_F.mono_right hF_arc_sub_range)
            hC_cpt
            (hC_disj_Fopen.mono_left (by
              rintro _ ⟨u, ⟨huO, _⟩, rfl⟩
              exact ⟨⟨u, ball_subset_closedBall huO⟩, huO,
                crossShell_core_eq_map F.disc ⟨u, ball_subset_closedBall huO⟩⟩))
            ((hVs_Z.mono_left hVs_bdy).mono_right hCav_sub_Z)
            hU_open hC_U hCo_U hM_U hVs_U hFarc_sub_U hρ_max_pos
        have hElim1 : ∀ x : ClosedD2, C₁.disc.core x ∈ range F.disc.core →
            C.disc.core x ∈ range F.disc.core ∧ x ≠ yS := fun x hxF => by
          have h := hC1_elim x hxF fun hxCo =>
            Set.disjoint_left.mp hCo_F (D_contr.disc.range_core_subset hxCo) hxF
          exact ⟨h.1, fun hEq => h.2 (congrArg Subtype.val hEq)⟩
        have hDist_gt : ∀ x : ClosedD2, C₁.disc.core x ∈ range F.disc.core →
            ρ₀ < ‖(x : Euc 2) - yS.1‖ := fun x hxF => by
          obtain ⟨hxC, hxne⟩ := hElim1 x hxF
          have hmem : (x : Euc 2) ∈ S_other := ⟨x, ⟨hxC, hxne⟩, rfl⟩
          have hnotB : (x : Euc 2) ∉ Metric.ball yS.1 r_sep := fun hb => hr_sep_sub hb hmem
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          have hrc : ρ_max = r_sep / 2 := rfl
          linarith
        have hCr1 : {x : ClosedD2 | C₁.disc.core x ∈ range F.disc.core}.Finite :=
          hCr.subset fun x hx => (hElim1 x hx).1
        have hCrF1 : {u : ClosedD2 | F.disc.core u ∈ range C₁.disc.core}.Finite := by
          refine hCrF.subset fun u ⟨x, hx⟩ => ?_
          have hgt := hDist_gt x ⟨u, hx.symm⟩
          exact ⟨x, (hZ1_eq x hgt.le).symm.trans hx⟩
        have hCard1 : hCr1.toFinset.card ≤ n := by
          have hlt : hCr1.toFinset.card < hCr.toFinset.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro x hx; exact hCr.mem_toFinset.mpr (hElim1 x (hCr1.mem_toFinset.mp hx)).1
            · intro hEq
              rw [← hEq] at hyS
              exact (hElim1 yS (hCr1.mem_toFinset.mp hyS)).2 rfl
          omega
        have hTr1 : ∀ x u : ClosedD2, C₁.disc.core x = F.disc.core u →
            manifoldTransverseSign4D orient (discCoreMap4D C₁.disc) (discCoreMap4D F.disc) x.1 u.1 ≠ 0 := by
          intro x u hEq
          have hgt := hDist_gt x ⟨u, hEq.symm⟩
          have hxO1 := (hCross_in_open C₁ hC1_open x u hEq).1
          rw [manifoldTransverseSign4D_congr_nhds orient (hZ1_nhds x hxO1 hgt) EventuallyEq.rfl]
          exact hTr x u ((hZ1_eq x hgt.le).symm.trans hEq)
        have hDs1 : ∀ x u : ClosedD2, C₁.disc.core x = F.disc.core u →
            ∀ w : ClosedD2, w ≠ x → C₁.disc.core w ≠ C₁.disc.core x := by
          intro x u hEq w hwx hEw
          have hgt := hDist_gt x ⟨u, hEq.symm⟩
          exact hDs x u ((hZ1_eq x hgt.le).symm.trans hEq) w hwx
            (hZ1_dp x w hgt.le hwx.symm hEw.symm).symm
        have hFs1 : ∀ x u : ClosedD2, C₁.disc.core x = F.disc.core u →
            ∀ v : ClosedD2, v ≠ u → F.disc.core v ≠ F.disc.core u := by
          intro x u hEq v hvu
          have hgt := hDist_gt x ⟨u, hEq.symm⟩
          exact hFs x u ((hZ1_eq x hgt.le).symm.trans hEq) v hvu
        have hC1_rng' : range C₁.disc.framing ⊆ range C.disc.framing ∪ (U_room \ C_avoid) := by
          refine hC1_rng.trans (union_subset (union_subset (union_subset subset_union_left ?_) ?_)
            (inter_subset_right.trans subset_union_right))
          · exact fun x hx => Or.inr ⟨hCo_U hx, fun hC => Set.disjoint_left.mp hCo_Z hx (hCav_sub_Z hC)⟩
          · exact fun x hx => Or.inr ⟨hM_U hx, fun hC => Set.disjoint_left.mp hM_Z hx (hCav_sub_Z hC)⟩
        obtain ⟨C_sep, hSep_disj, hSep_open, hSep_rng, ⟨R₂, hR2_lt, hR2_col⟩,
            hSep_sign, hSep_fin, hSep_nt, hSep_bal⟩ :=
          ih C₁ hC1_open hC1_sign hC1_fin hC1_nt hCr1 hCrF1 hTr1 hDs1 hFs1 hCard1
        refine ⟨C_sep, hSep_disj, hSep_open,
          hSep_rng.trans (union_subset hC1_rng' subset_union_right),
          ⟨max R₁ R₂, max_lt hR1_lt hR2_lt, fun p hp =>
            (hR2_col p ((le_max_right _ _).trans hp)).trans (hR1_col p ((le_max_left _ _).trans hp))⟩,
          hSep_sign, hSep_fin, hSep_nt, hSep_bal.trans hC1_bal⟩
  exact hMain hCross_fin.toFinset.card D hD_open_U hD_sign hD_fin hD_nt
    hCross_fin hCrossF_fin hCross_transv hCross_Dsimple hCross_Fsimple le_rfl

end IteratedElim

/-! ## Part 4 — Formal Non-Embedded Dual Collision Obstruction -/

section DualCollisionObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Formal Non-Embedded Dual Collision Obstruction on `SwarmSepSingleGropeBalancedCaps`**:
Whenever a single-grope balanced cap `(B k).cap i` has at least one transverse self-double-point
`a ≠ c`, EVERY sufficiently small normal pushoff `discOffsetCore4D ((B k).cap i).disc w` (`‖w‖ < ε`)
necessarily intersects `range ((B k).cap i).disc.core`. Thus exterior dual contractions built from
small parallel pushoffs of a non-embedded dual cap cannot remain disjoint from that dual cap. -/
theorem swarm_crossShell_nonEmbeddedDual_collision_obstruction
    {Q : P1BGeometricHandoffV3 OG N₀ G_W} {k : OG.κ}
    (B : SwarmSepSingleGropeBalancedCaps Q k) (i : Height2CapIndex (G_W k))
    (hHasDP : ∃ a c : ClosedD2, a ≠ c ∧ (B.cap i).disc.core a = (B.cap i).disc.core c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Euc2, ‖w‖ < ε →
      ¬ Disjoint (discOffsetCore4D (B.cap i).disc w '' ClosedD2)
        (range (B.cap i).disc.core) := by
  have hint : ∀ x y : ClosedD2, x ≠ y → (B.cap i).disc.core x = (B.cap i).disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    suffices h : ∀ a c : ClosedD2, a ≠ c →
        (B.cap i).disc.core a = (B.cap i).disc.core c → ‖(a : Euc2)‖ < 1 from
      fun x y hxy hEq => ⟨h x y hxy hEq, h y x hxy.symm hEq.symm⟩
    intro a c hac hEq
    by_contra hge
    have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
    exact hac (Subtype.ext ((B.cap i).zeroSheetPush_boundary_unique ha1 c.2
      (((B.cap i).zeroSheetPush_eq_core a).trans
        (hEq.trans ((B.cap i).zeroSheetPush_eq_core c).symm))).symm)
  obtain ⟨ε, hε0, _, hpar⟩ :=
    disc_parallelOffset_signs P.orient (B.cap i).disc hint (B.cap_sign i) (B.cap_finite i)
  refine ⟨ε, hε0, fun w hw hdisj => ?_⟩
  obtain ⟨a, c, hac, hEq⟩ := hHasDP
  obtain ⟨e, _⟩ := hpar 0 w (by simpa using hε0) hw
  let q := e ⟨(a, c), hac, hEq⟩
  have hmem_core : (B.cap i).disc.core q.1.1 ∈ range (B.cap i).disc.core := ⟨q.1.1, rfl⟩
  have hmem_off : (B.cap i).disc.core q.1.1 ∈
      discOffsetCore4D (B.cap i).disc w '' ClosedD2 := by
    refine ⟨q.1.2.1, q.1.2.2, ?_⟩
    have h0 : discOffsetCore4D (B.cap i).disc 0 q.1.1.1 = (B.cap i).disc.core q.1.1 :=
      (B.cap i).disc.extMap_eq (q.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact q.2.2.symm.trans h0
  exact Set.disjoint_left.mp hdisj hmem_off hmem_core

end DualCollisionObstruction

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarm_crossShell_v3_selfDisjoint_dualContraction_ST
#print axioms Poincare4DModern.Core.swarm_crossShell_v3_eliminate_single_crossing_balanced_ST
#print axioms Poincare4DModern.Core.swarm_crossShell_eliminate_all_crossings_balanced_ST
#print axioms Poincare4DModern.Core.swarm_crossShell_nonEmbeddedDual_collision_obstruction
