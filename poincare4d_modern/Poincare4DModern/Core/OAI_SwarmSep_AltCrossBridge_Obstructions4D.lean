import Poincare4DModern.Core.OAI_SwarmSep_AltBdyTwist_SingleGrope4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_GlobalSep4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_SymPrep4D
import Poincare4DModern.DiffTop.InvarianceOfDomain4D

/-!
# AltCrossBridge (Part 1) — Formal 4D Topological & Seam Obstructions
(`OAI_SwarmSep_AltCrossBridge_Obstructions4D`)

Establishes two completely unconditional, kernel-checked 4D topological obstructions explaining
the exact boundary between AGY #23 v3 (`AltBdyTwist_SingleGrope4D`), AGY #24 v2
(`CrossShell_GlobalSep4D`), and literal `P1BHeight2CoreCapSeparationV3_v2`:

1. **Part 1 — Algebraic Degree-1 Circle-Crush & Brouwer `D² → S¹` Obstruction**:
   - `altCrossCrushS1`: explicit continuous map `BoundaryS1 → BoundaryS1` crushing `{θ 0 ≥ 1/2}`
     to `torusBaseE0 = (1, 0)` while never hitting `-θ` anywhere on `BoundaryS1`.
   - `altCross_no_disk_extending_crushS1`: proves via the linear chord homotopy on `{1/2 ≤ ‖u‖ ≤ 1}`
     and `DiffTop.no_retraction_stdDisk 1` that no continuous map `ClosedD2 → BoundaryS1` extends
     `altCrossCrushS1`.

2. **Part 2 — Unconditional Refutation of AGY #24's Arbitrary-`Z_fix` Seam
   (`CrossShellEvenOnlyCoreSepHyp` & `CrossShellEvenOnlyBalancedSepHyp`)**:
   - `altCross_exists_handle_S1_crush_open`: for ANY height-2 grope `G_W k`, constructs an explicit
     open neighborhood `V ⊇ crossShellExtCoreBody (G_W k)` and a continuous map `π : C(V, BoundaryS1)`
     restricting to `altCrossCrushS1` on the top-cap attaching circle `height2CapBoundary (G_W k) i`.
   - `altCross_not_crossShellEvenOnlyCoreSepHyp` & `altCross_not_crossShellEvenOnlyBalancedSepHyp`:
     instantiates `Z_fix := Vᶜ` to prove unconditionally **`¬ CrossShellEvenOnlyCoreSepHyp Q`**
     and **`¬ CrossShellEvenOnlyBalancedSepHyp Q`** whenever ANY `k : OG.κ` admits
     `SwarmSepSingleGropeBalancedCaps Q k` (showing that the 2-round arbitrary-`Z_fix` seam is
     over-constrained and must be replaced by either the habitable 3-pass seam
     `CrossShellThreePassBalancedSepHyp Q` or a structured odd-carrier seam).

3. **Part 3 — Formal Immersed-Dual & Crossing-Dual Parallel-Offset Collision Obstructions**:
   - `altCross_sphere_transverse_offset_hit`: proves via `local_manifold_transverse_stability_normal_pert`
     that whenever two `CInfFramedSphere`s `S₁, S₂` have a transverse intersection point, EVERY
     sufficiently small normal pushoff `S₁.extMap (·, w)` (`‖w‖ < ε`) intersects `range S₂.core`.
   - `altCross_immersedDual_collision_obstruction` & `altCross_crossingDuals_collision_obstruction`:
     proves that whenever `Q.dual k` has a transverse self-double-point OR crosses `Q.dual l`
     (`l ≠ k`) transversely, EVERY sufficiently small normal pushoff of `Q.dual k` collides with
     `range (Q.dual k).framing` (resp. `range (Q.dual l).framing`), directly obstructing parallel-dual
     root tubing under `V3BalancedCoreCaps_v2.cap_dual`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Degree-1 Circle-Crush `altCrossCrushS1` & `no_retraction_stdDisk 1` -/

section CircleCrushObstruction

/-- Explicit continuous map on `Euc2` mapping `BoundaryS1 → BoundaryS1`, crushing the arc
`{z 0 ≥ 1/2}` constantly to `torusBaseE0 = (1, 0)` and wrapping `{z 0 ≤ 1/2}` monotonically
onto `BoundaryS1` with degree `+1` and `altCrossCrushS1 z ≠ -z` everywhere on `BoundaryS1`. -/
def altCrossCrushS1 (z : Euc2) : Euc2 :=
  if z 0 ≤ (1 / 2 : ℝ) then
    WithLp.toLp 2 ![(4 * z 0 + 1) / 3,
      z 1 * Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0)))]
  else torusBaseE0

lemma altCrossCrushS1_eq_baseE0 {z : Euc2} (hz : (1 / 2 : ℝ) ≤ z 0) :
    altCrossCrushS1 z = torusBaseE0 := by
  unfold altCrossCrushS1
  split_ifs with hle
  · have heq : z 0 = 1 / 2 := le_antisymm hle hz
    ext i; fin_cases i
    · simp [torusBaseE0, heq]; norm_num
    · simp [torusBaseE0, heq]
  · rfl

lemma altCrossCrushS1_mem_sphere {z : Euc2} (hz : z ∈ BoundaryS1) :
    altCrossCrushS1 z ∈ BoundaryS1 := by
  rw [BoundaryS1, mem_sphere_zero_iff_norm] at hz ⊢
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have h := euc2_norm_sq_expand z
    rw [hz, one_pow] at h
    exact h.symm
  unfold altCrossCrushS1
  split_ifs with hle
  · have hden : 0 < 1 - z 0 := by linarith
    have hnum : 0 ≤ 8 * (1 - 2 * z 0) / (9 * (1 - z 0)) :=
      div_nonneg (by linarith) (by linarith)
    have hnorm_sq : ‖(WithLp.toLp 2 ![(4 * z 0 + 1) / 3,
        z 1 * Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0)))] : Euc2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, Real.sq_sqrt hnum]
      have hz1_sq : z 1 ^ 2 = (1 - z 0) * (1 + z 0) := by nlinarith
      rw [hz1_sq]
      field_simp [hden.ne']
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(4 * z 0 + 1) / 3,
      z 1 * Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0)))] : Euc2)]
  · rw [torusBaseE0]
    have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)]

lemma altCrossCrushS1_ne_neg {z : Euc2} (hz : z ∈ BoundaryS1) :
    altCrossCrushS1 z ≠ -z := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have h := euc2_norm_sq_expand z; rw [hnorm, one_pow] at h; exact h.symm
  intro hEq
  unfold altCrossCrushS1 at hEq
  split_ifs at hEq with hle
  · have h0 := congrArg (fun v : Euc2 => v 0) hEq
    have h1 := congrArg (fun v : Euc2 => v 1) hEq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply] at h0 h1
    have hz0 : z 0 = -(1 / 7 : ℝ) := by linarith
    have hz1_sq : z 1 ^ 2 = 48 / 49 := by nlinarith
    have hz1_ne : z 1 ≠ 0 := by intro h0'; rw [h0'] at hz1_sq; norm_num at hz1_sq
    have hrad_pos : 0 < 8 * (1 - 2 * z 0) / (9 * (1 - z 0)) := by rw [hz0]; norm_num
    have hsqrt_pos : 0 < Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0))) := Real.sqrt_pos.mpr hrad_pos
    have hfac : z 1 * (Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0))) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact hz1_ne h
    · linarith
  · have h0 := congrArg (fun v : Euc2 => v 0) hEq
    simp only [torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero, PiLp.neg_apply] at h0
    linarith

lemma continuousOn_altCrossCrushS1 :
    ContinuousOn altCrossCrushS1 {z : Euc2 | z 0 ≤ 1} := by
  let g₁ : Euc2 → Euc2 := fun z =>
    WithLp.toLp 2 ![(4 * z 0 + 1) / 3,
      z 1 * Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0)))]
  have hg₁_cont : ContinuousOn g₁ {z : Euc2 | z 0 ≤ 1 / 2} := by
    have hp0 : Continuous (fun z : Euc2 => z 0) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) |>.continuous
    have hp1 : Continuous (fun z : Euc2 => z 1) := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) |>.continuous
    have hden_ne : ∀ z ∈ ({z : Euc2 | z 0 ≤ 1 / 2} : Set Euc2), 9 * (1 - z 0) ≠ 0 := by
      intro z hz; change z 0 ≤ 1 / 2 at hz; linarith
    have hrad : ContinuousOn (fun z : Euc2 => 8 * (1 - 2 * z 0) / (9 * (1 - z 0)))
        {z : Euc2 | z 0 ≤ 1 / 2} :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul hp0))).continuousOn.div
        (continuous_const.mul (continuous_const.sub hp0)).continuousOn hden_ne
    have hc0 : ContinuousOn (fun z : Euc2 => (4 * z 0 + 1) / 3) {z : Euc2 | z 0 ≤ 1 / 2} :=
      (((continuous_const.mul hp0).add continuous_const).div_const 3).continuousOn
    have hc1 : ContinuousOn (fun z : Euc2 => z 1 * Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0))))
        {z : Euc2 | z 0 ≤ 1 / 2} :=
      hp1.continuousOn.mul (Real.continuous_sqrt.comp_continuousOn hrad)
    have hfun : g₁ = fun z => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(4 * z 0 + 1) / 3, z 1 * Real.sqrt (8 * (1 - 2 * z 0) / (9 * (1 - z 0)))] := rfl
    rw [hfun]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn ?_
    rw [continuousOn_pi]
    intro i; fin_cases i
    · simpa using hc0
    · simpa using hc1
  have hcl₁ : IsClosed {z : Euc2 | z 0 ≤ (1 / 2 : ℝ)} :=
    isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) |>.continuous) continuous_const
  have hcl₂ : IsClosed {z : Euc2 | (1 / 2 : ℝ) ≤ z 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) |>.continuous)
  have hcont_all : ContinuousOn altCrossCrushS1 ({z : Euc2 | z 0 ≤ (1 / 2 : ℝ)} ∪ {z : Euc2 | (1 / 2 : ℝ) ≤ z 0}) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl₁ hcl₂
    · exact hg₁_cont.congr fun z hz => by
        have hz' : z 0 ≤ 1 / 2 := hz
        unfold altCrossCrushS1; rw [ite_eq_left hz']
    · exact continuousOn_const.congr fun z hz => altCrossCrushS1_eq_baseE0 hz
  exact hcont_all.mono fun z _ => le_total (z 0) (1 / 2)

lemma continuous_altCrossCrushS1_on_sphere :
    Continuous (fun z : BoundaryS1 =>
      (⟨altCrossCrushS1 z.1, altCrossCrushS1_mem_sphere z.2⟩ : BoundaryS1)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuousOn_altCrossCrushS1.comp_continuous continuous_subtype_val fun z => ?_
  have h1 : ‖(z : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hle := PiLp.norm_apply_le z.1 (0 : Fin 2)
  rw [Real.norm_eq_abs, h1] at hle
  exact (le_abs_self (z.1 0)).trans hle

/-- **No-Disk-Extension Theorem for `altCrossCrushS1`**:
By the linear chord homotopy from `id` to `altCrossCrushS1` on `{1/2 ≤ ‖u‖ ≤ 1}` and
`DiffTop.no_retraction_stdDisk 1`, NO continuous map `g : ClosedD2 → BoundaryS1` can satisfy
`g(z) = altCrossCrushS1(z)` on `BoundaryS1`. -/
theorem altCross_no_disk_extending_crushS1 :
    ¬ ∃ g : C(ClosedD2, BoundaryS1),
      ∀ z : BoundaryS1, (g ⟨z.1, Metric.sphere_subset_closedBall z.2⟩).1 = altCrossCrushS1 z.1 := by
  rintro ⟨g, hg⟩
  have hchord_ne : ∀ (t : ℝ) (z : Euc2), 0 ≤ t → t ≤ 1 → z ∈ BoundaryS1 →
      (1 - t) • z + t • altCrossCrushS1 z ≠ 0 := by
    intro t z ht0 ht1 hz hzero
    have hnorm_z : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hnorm_c : ‖altCrossCrushS1 z‖ = 1 := mem_sphere_zero_iff_norm.mp (altCrossCrushS1_mem_sphere hz)
    have heq : (1 - t) • z = -(t • altCrossCrushS1 z) := eq_neg_of_add_eq_zero_left hzero
    have hn : ‖(1 - t) • z‖ = ‖-(t • altCrossCrushS1 z)‖ := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg ht0, hnorm_z, hnorm_c, mul_one, mul_one] at hn
    have ht_half : t = 1 / 2 := by linarith
    rw [ht_half] at hzero
    have hsum : altCrossCrushS1 z = -z := by
      have h2 : (1 / 2 : ℝ) • (z + altCrossCrushS1 z) = 0 := by
        rw [smul_add]; convert hzero using 2; norm_num
      have h3 : z + altCrossCrushS1 z = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
      exact eq_neg_of_add_eq_zero_right h3
    exact altCrossCrushS1_ne_neg hz hsum
  let chordRaw : Euc2 → Euc2 := fun u =>
    let t := 2 - 2 * ‖u‖
    let w := ‖u‖⁻¹ • u
    (1 - t) • w + t • altCrossCrushS1 w
  let chordAnn : Euc2 → Euc2 := fun u => ‖chordRaw u‖⁻¹ • chordRaw u
  let rawRetr : Euc2 → Euc2 := fun u =>
    if h : ‖u‖ ≤ 1 / 2 then
      (g ⟨(2 : ℝ) • u, by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith⟩).1
    else chordAnn u
  have hmem_inner : ∀ u : Euc2, ‖u‖ ≤ 1 / 2 → (2 : ℝ) • u ∈ ClosedD2 := fun u hu => by
    rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hnorm_unit : ∀ u : Euc2, (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖⁻¹ • u ∈ BoundaryS1 := fun u hu => by
    have hpos : 0 < ‖u‖ := by linarith
    rw [BoundaryS1, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hchord_pos : ∀ u : Euc2, (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ ≤ 1 → chordRaw u ≠ 0 := fun u hlo hhi =>
    hchord_ne (2 - 2 * ‖u‖) (‖u‖⁻¹ • u) (by linarith) (by linarith) (hnorm_unit u hlo)
  have hraw_sph : ∀ u : ClosedD2, rawRetr u.1 ∈ BoundaryS1 := fun u => by
    unfold rawRetr
    split_ifs with hle
    · exact (g ⟨(2 : ℝ) • u.1, hmem_inner u.1 hle⟩).2
    · have hlo : 1 / 2 ≤ ‖u.1‖ := le_of_not_ge hle
      have hhi : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      have hne : chordRaw u.1 ≠ 0 := hchord_pos u.1 hlo hhi
      have hnpos : 0 < ‖chordRaw u.1‖ := norm_pos_iff.mpr hne
      rw [BoundaryS1, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hnpos, inv_mul_cancel₀ hnpos.ne']
  have hraw_cont : ContinuousOn rawRetr ClosedD2 := by
    let S₁ : Set Euc2 := {u : Euc2 | ‖u‖ ≤ (1 / 2 : ℝ)}
    let S₂ : Set Euc2 := {u : Euc2 | (1 / 2 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    have hS₁_cl : IsClosed S₁ := isClosed_le continuous_norm continuous_const
    have hS₂_cl : IsClosed S₂ :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hcont₁ : ContinuousOn rawRetr S₁ := by
      let f0 : S₁ → ClosedD2 := fun u => ⟨(2 : ℝ) • u.1, hmem_inner u.1 u.2⟩
      have hf0_val : Continuous (fun u : S₁ => (2 : ℝ) • u.1) :=
        (continuous_const : Continuous fun _ : S₁ => (2 : ℝ)).smul continuous_subtype_val
      have hf0 : Continuous f0 := hf0_val.subtype_mk fun u => hmem_inner u.1 u.2
      have hf₁ : Continuous (fun u : S₁ => (g (f0 u)).1) :=
        continuous_subtype_val.comp (g.continuous.comp hf0)
      rw [continuousOn_iff_continuous_domRestrict]
      refine hf₁.congr fun u => ?_
      change (g ⟨(2 : ℝ) • u.1, hmem_inner u.1 u.2⟩).1 = rawRetr u.1
      have hu2 : ‖u.1‖ ≤ 1 / 2 := u.2
      unfold rawRetr; rw [dite_eq_left hu2]
    have hcont₂ : ContinuousOn rawRetr S₂ := by
      have hw_cont : ContinuousOn (fun u : Euc2 => ‖u‖⁻¹ • u) S₂ :=
        (continuous_norm.continuousOn.inv₀ fun u hu => by linarith [hu.1]).smul continuousOn_id
      have hc_cont : ContinuousOn (fun u : Euc2 => altCrossCrushS1 (‖u‖⁻¹ • u)) S₂ :=
        continuousOn_altCrossCrushS1.comp hw_cont fun u hu => by
          have h1 := mem_sphere_zero_iff_norm.mp (hnorm_unit u hu.1)
          have hle := PiLp.norm_apply_le (‖u‖⁻¹ • u) (0 : Fin 2)
          rw [Real.norm_eq_abs, h1] at hle
          exact (le_abs_self _).trans hle
      have ht_cont : ContinuousOn (fun u : Euc2 => (2 : ℝ) - 2 * ‖u‖) S₂ :=
        (continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn
      have hcr_cont : ContinuousOn chordRaw S₂ :=
        ((continuousOn_const.sub ht_cont).smul hw_cont).add (ht_cont.smul hc_cont)
      have hca_cont : ContinuousOn chordAnn S₂ :=
        (continuous_norm.comp_continuousOn hcr_cont |>.inv₀ fun u hu =>
          norm_ne_zero_iff.mpr (hchord_pos u hu.1 hu.2)).smul hcr_cont
      refine hca_cont.congr fun u hu => ?_
      unfold rawRetr
      split_ifs with hle
      · have hhalf : ‖u‖ = 1 / 2 := le_antisymm hle hu.1
        have h2u_eq : (2 : ℝ) • u = ‖u‖⁻¹ • u := by rw [hhalf]; norm_num
        have h2u_sph : (2 : ℝ) • u ∈ BoundaryS1 := by rw [h2u_eq]; exact hnorm_unit u hu.1
        have hval : (g ⟨(2 : ℝ) • u, hmem_inner u hle⟩).1 = altCrossCrushS1 (‖u‖⁻¹ • u) := by
          have := hg ⟨(2 : ℝ) • u, h2u_sph⟩
          simpa [h2u_eq] using this
        have hcr_eq : chordRaw u = altCrossCrushS1 (‖u‖⁻¹ • u) := by
          dsimp only [chordRaw]; rw [hhalf]; norm_num
        have hcr_norm : ‖chordRaw u‖ = 1 := by
          rw [hcr_eq]; exact mem_sphere_zero_iff_norm.mp (altCrossCrushS1_mem_sphere (hnorm_unit u hu.1))
        dsimp only [chordAnn]
        rw [hval, hcr_norm, inv_one, one_smul, hcr_eq]
      · rfl
    exact (hcont₁.union_of_isClosed hcont₂ hS₁_cl hS₂_cl).mono fun u hu => by
      have h1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      rcases le_total ‖u‖ (1 / 2) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, h1⟩
  let retr : C(stdDisk 2, stdSphere 1) :=
    ⟨fun u => ⟨rawRetr u.1, hraw_sph u⟩,
      Continuous.subtype_mk (hraw_cont.comp_continuous continuous_subtype_val fun u => u.2) _⟩
  refine no_retraction_stdDisk 1 ⟨retr, fun z => Subtype.ext ?_⟩
  have hz1 : ‖(z : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  change rawRetr z.1 = z.1
  unfold rawRetr
  rw [dite_eq_right (by linarith)]
  dsimp only [chordAnn, chordRaw]
  rw [hz1]; norm_num [hz1]

end CircleCrushObstruction

/-! ## Part 2 — Unconditional Refutation of `CrossShellEvenOnlyCoreSepHyp` &
`CrossShellEvenOnlyBalancedSepHyp` -/

section EvenOnlySeamRefutation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

private lemma altCross_isCompact_inter_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set X} {f : X → Y} {C : Set Y}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hC : IsClosed C) :
    IsCompact (K ∩ f ⁻¹' C) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcl : IsClosed ((f ∘ Subtype.val : K → Y) ⁻¹' C) :=
    hC.preimage (continuousOn_iff_continuous_domRestrict.mp hf)
  have himg : Subtype.val '' ((f ∘ Subtype.val : K → Y) ⁻¹' C) = K ∩ f ⁻¹' C := by
    ext x; constructor
    · rintro ⟨⟨y, hy⟩, hyC, rfl⟩; exact ⟨hy, hyC⟩
    · rintro ⟨hxK, hxC⟩; exact ⟨⟨x, hxK⟩, hxC, rfl⟩
  rw [← himg]
  exact hcl.isCompact.image continuous_subtype_val

/-- **Handle `S¹`-Crush Open Neighborhood (`altCross_exists_handle_S1_crush_open`)**:
For ANY height-2 grope `G_W k`, constructs an explicit open neighborhood `V` of
`crossShellExtCoreBody (G_W k)` and a continuous map `π : C(V, BoundaryS1)` restricting to
`altCrossCrushS1` on the canonical Stage-2 `A`-basis attaching circle
`height2CapBoundary (G_W k) i₀`. -/
theorem altCross_exists_handle_S1_crush_open
    {k : OG.κ} (G : SmoothModelHeight2Grope4D (OG.b_W k)) :
    let j₀ : Fin G.stage1.toThickened.genus := ⟨0, G.stage1.genus_pos⟩
    let h₀ : Fin (G.stage2A j₀).toThickened.genus := ⟨0, (G.stage2A j₀).genus_pos⟩
    let i₀ : Height2CapIndex G := ⟨.inl j₀, .inl h₀⟩
    ∃ (V : Set M) (_hV_open : IsOpen V) (_hV_sup : crossShellExtCoreBody G ⊆ V)
      (π : C(V, BoundaryS1)),
      ∀ z : BoundaryS1,
        let q : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
        ∃ hzV : (height2CapBoundary G i₀).map q ∈ V,
          (π ⟨(height2CapBoundary G i₀).map q, hzV⟩).1 = altCrossCrushS1 z.1 := by
  classical
  let j₀ : Fin G.stage1.toThickened.genus := ⟨0, G.stage1.genus_pos⟩
  let S := G.stage2A j₀
  let h₀ : Fin S.toThickened.genus := ⟨0, S.genus_pos⟩
  let i₀ : Height2CapIndex G := ⟨.inl j₀, .inl h₀⟩
  let K_tor : Set Euc4 := modelPuncturedTorus4D
  have hKtor_cpt : IsCompact K_tor := crossShell_isCompact_modelPuncturedTorus4D
  let U0 : Set Euc4 := S.torusOpenDom h₀ ∩ torusThickOpenDom
  have hU0_open : IsOpen U0 := (S.isOpen_torusOpenDom h₀).inter isOpen_torusThickOpenDom
  have hKtor_U0 : K_tor ⊆ U0 := fun w hw =>
    ⟨S.torus_subset_dom h₀ hw, modelPuncturedTorus4D_subset_openDom hw⟩
  obtain ⟨W0, inv, hW0_open, hKtor_W0, hW0_U0, -, -, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hU0_open hKtor_cpt hKtor_U0
      ((S.contMDiffOn_torusMap h₀).mono inter_subset_left)
      (fun z hz => S.bij_fderiv_torusMap h₀ z hz.1) (S.injOn_torus h₀)
  -- Fixed compact remainder `R_fixed` of `crossShellExtCoreBody G` outside `{θ 0 < 3/4}` on handle `h₀`:
  let K_base : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  let K_rest_body : Set M :=
    (⋃ j : Fin G.stage1.toThickened.genus, G.stage1.torusMap j '' K_tor) ∪
    (⋃ j : {j : Fin G.stage1.toThickened.genus // j ≠ j₀}, (G.stage2A j.1).toThickened.thickening) ∪
    (⋃ j : Fin G.stage1.toThickened.genus, (G.stage2B j).toThickened.thickening) ∪
    (⋃ h : {h : Fin S.toThickened.genus // h ≠ h₀}, S.torusMap h.1 '' K_tor)
  let K_seam_part : Set M :=
    S.torusMap h₀ '' (K_tor ∩ {w : Euc4 | (3 / 4 : ℝ) ≤ (torusThickInvTheta w) 0})
  let R_fixed : Set M := K_rest_body ∪ K_base ∪ K_seam_part
  have hR_closed : IsClosed R_fixed := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hpdb_cl : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      have hEq : puncturedDiscBase S.toThickened.genus S.genus_pos =
          ⋂ j : Fin S.toThickened.genus,
            {p : StandardHandle | punctureRadius S.toThickened.genus ≤
              ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖} := by
        ext p; simp [puncturedDiscBase]
      rw [hEq]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have hc_base : IsCompact K_base :=
      (hpdb_cl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)
    have hc_rest : IsCompact K_rest_body :=
      (((isCompact_iUnion fun j => hKtor_cpt.image_of_continuousOn
          ((G.stage1.contMDiffOn_torusMap j).continuousOn.mono (G.stage1.torus_subset_dom j))).union
        (isCompact_iUnion fun j : {j // j ≠ j₀} => (G.stage2A j.1).toThickened.isCompact_thickening)).union
        (isCompact_iUnion fun j => (G.stage2B j).toThickened.isCompact_thickening)).union
        (isCompact_iUnion fun h : {h // h ≠ h₀} => hKtor_cpt.image_of_continuousOn
          ((S.contMDiffOn_torusMap h.1).continuousOn.mono (S.torus_subset_dom h.1)))
    have hθ0_cont : ContinuousOn (fun w : Euc4 => (torusThickInvTheta w) 0) K_tor :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn).mono
          modelPuncturedTorus4D_subset_openDom
    have hc_sub : IsCompact (K_tor ∩ {w : Euc4 | (3 / 4 : ℝ) ≤ (torusThickInvTheta w) 0}) :=
      altCross_isCompact_inter_preimage hKtor_cpt hθ0_cont isClosed_Ici
    have hc_seam : IsCompact K_seam_part :=
      hc_sub.image_of_continuousOn
        ((S.contMDiffOn_torusMap h₀).continuousOn.mono (inter_subset_left.trans (S.torus_subset_dom h₀)))
    exact ((hc_rest.union hc_base).union hc_seam).isClosed
  -- Disjointness of `S.torusMap h₀ '' (K_tor ∩ {θ 0 ≤ 1/2})` from `R_fixed`:
  have hK0_disj_R : ∀ w ∈ K_tor, (torusThickInvTheta w) 0 ≤ (1 / 2 : ℝ) → S.torusMap h₀ w ∉ R_fixed := by
    intro w hw hθ_le hmem
    rcases hmem with (hrest | hbase) | hseam
    · have hdisj_all := stage2_torus_disjoint_rest_of_body G (.inl j₀) h₀
      rcases hrest with ((hs1 | hs2a) | hs2b) | htor_other
      · rcases mem_iUnion.mp hs1 with ⟨j, hj⟩
        have hs1_mem : S.torusMap h₀ w ∈ G.stage1.toThickened.thickening := by
          rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
        exact Set.disjoint_left.mp hdisj_all ⟨w, hw, rfl⟩ (Or.inl hs1_mem)
      · rcases mem_iUnion.mp hs2a with ⟨⟨j, hjne⟩, hj⟩
        have hne_sum : (Sum.inl j₀ : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) ≠
            Sum.inl j := by simp [hjne.symm]
        have hpw := G.stage2_pw_disjoint hne_sum
        have hmemS : S.torusMap h₀ w ∈ S.toThickened.thickening := by
          rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨h₀, w, hw, rfl⟩)
        exact Set.disjoint_left.mp hpw hmemS hj
      · rcases mem_iUnion.mp hs2b with ⟨j, hj⟩
        have hne_sum : (Sum.inl j₀ : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) ≠
            Sum.inr j := by simp
        have hpw := G.stage2_pw_disjoint hne_sum
        have hmemS : S.torusMap h₀ w ∈ S.toThickened.thickening := by
          rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨h₀, w, hw, rfl⟩)
        exact Set.disjoint_left.mp hpw hmemS hj
      · rcases mem_iUnion.mp htor_other with ⟨⟨h', hne⟩, hh'⟩
        exact Set.disjoint_left.mp (S.torus_pw_disjoint hne.symm) ⟨w, hw, rfl⟩ hh'
    · have hmem_inter : S.torusMap h₀ w ∈ K_base ∩ (S.torusMap h₀ '' K_tor) :=
        ⟨hbase, w, hw, rfl⟩
      rw [S.base_inter_torus h₀] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p0, hp0_seam, rfl⟩, hEq⟩
      let u0 : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ •
        ((p0.1 : Euc2) - punctureCenter S.toThickened.genus h₀)
      have hu0_norm : ‖u0‖ = 1 := by
        dsimp only [u0]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
          hp0_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']
      let p : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0_norm.le⟩, p0.2),
        mem_sphere_zero_iff_norm.mpr hu0_norm⟩
      have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos h₀ p = p0 := by
        refine Prod.ext (Subtype.ext ?_) rfl
        change punctureCenter S.toThickened.genus h₀ +
          punctureRadius S.toThickened.genus •
            ((punctureRadius S.toThickened.genus)⁻¹ •
              ((p0.1 : Euc2) - punctureCenter S.toThickened.genus h₀)) = p0.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      rw [← hp_eq, S.seam_glue h₀ p] at hEq
      have hw_eq : w = torusThickMap (S.seamParam h₀ ⟨p.1.1.1, p.2⟩).1.1.1
          (S.seamParam h₀ ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 :=
        S.injOn_torus h₀ hw
          ⟨((S.seamParam h₀ ⟨p.1.1.1, p.2⟩).1, p.1.2),
            ⟨le_of_eq (S.seamParam h₀ ⟨p.1.1.1, p.2⟩).2.symm, mem_univ _⟩, rfl⟩ hEq.symm
      rw [hw_eq] at hθ_le
      set θ := (S.seamParam h₀ ⟨p.1.1.1, p.2⟩).1.1
      set φ := (S.seamParam h₀ ⟨p.1.1.1, p.2⟩).1.2
      have hsum : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
        (S.seamParam h₀ ⟨p.1.1.1, p.2⟩).2
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [hinv.1] at hθ_le
      have hθsq : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand θ.1
        rw [mem_sphere_zero_iff_norm.mp θ.2] at hs
        linarith only [hs]
      linarith only [hθsq, hsum, sq_nonneg ‖(φ : Euc2) - torusBaseE0‖, hθ_le]
    · rcases hseam with ⟨w', ⟨hw'K, hw'θ⟩, hEq⟩
      have hww' : w = w' := S.injOn_torus h₀ hw hw'K hEq.symm
      rw [hww'] at hθ_le
      have hw'θ' : (3 / 4 : ℝ) ≤ (torusThickInvTheta w') 0 := hw'θ
      linarith
  -- Construct open `W_good ⊇ K_tor` inside `W0`:
  have hθ0_W0 : ContinuousOn (fun w : Euc4 => (torusThickInvTheta w) 0) W0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn).mono
        fun _ hw => (hW0_U0 hw).2
  let W_good : Set Euc4 :=
    (W0 ∩ {w : Euc4 | (1 / 2 : ℝ) < (torusThickInvTheta w) 0}) ∪
    (W0 ∩ S.torusMap h₀ ⁻¹' R_fixedᶜ)
  have hWgood_open : IsOpen W_good :=
    (hθ0_W0.isOpen_inter_preimage hW0_open isOpen_Ioi).union
      (((S.contMDiffOn_torusMap h₀).continuousOn.mono fun _ hw => (hW0_U0 hw).1).isOpen_inter_preimage
        hW0_open hR_closed.isOpen_compl)
  have hKtor_Wgood : K_tor ⊆ W_good := fun w hw => by
    by_cases hgt : (1 / 2 : ℝ) < (torusThickInvTheta w) 0
    · exact Or.inl ⟨hKtor_W0 hw, hgt⟩
    · exact Or.inr ⟨hKtor_W0 hw, hK0_disj_R w hw (le_of_not_gt hgt)⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hKtor_cpt.exists_thickening_subset_open hWgood_open hKtor_Wgood
  let δ : ℝ := δ₂ / 2
  have hδ_pos : 0 < δ := half_pos hδ₂_pos
  have hcth_sub_Wgood : Metric.cthickening δ K_tor ⊆ W_good := fun x hx => by
    apply hδ₂_sub
    rw [Metric.mem_thickening_iff_infEDist_lt]
    exact lt_of_le_of_lt (Metric.mem_cthickening_iff.mp hx)
      ((ENNReal.ofReal_lt_ofReal_iff hδ₂_pos).mpr (by dsimp only [δ]; linarith))
  have hcth_sub_W0 : Metric.cthickening δ K_tor ⊆ W0 :=
    hcth_sub_Wgood.trans (union_subset inter_subset_left inter_subset_left)
  have hcth_cpt : IsCompact (Metric.cthickening δ K_tor) :=
    isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hKtor_cpt.isBounded.cthickening)
  -- Open sets `U_A` (on handle `h₀`) and `U_B` (complement of compact `K_hide`):
  let W_A : Set Euc4 := Metric.thickening δ K_tor ∩ {w : Euc4 | (torusThickInvTheta w) 0 < (3 / 4 : ℝ)}
  have hWA_sub_W0 : W_A ⊆ W0 := inter_subset_left.trans ((Metric.thickening_subset_cthickening δ K_tor).trans hcth_sub_W0)
  have hWA_open : IsOpen W_A := by
    have hEq : W_A = (W0 ∩ Metric.thickening δ K_tor) ∩ (W0 ∩ {w : Euc4 | (torusThickInvTheta w) 0 < (3 / 4 : ℝ)}) := by
      ext w; constructor
      · intro hw; exact ⟨⟨hWA_sub_W0 hw, hw.1⟩, ⟨hWA_sub_W0 hw, hw.2⟩⟩
      · intro hw; exact ⟨hw.1.2, hw.2.2⟩
    rw [hEq]
    exact (hW0_open.inter Metric.isOpen_thickening).inter
      (hθ0_W0.isOpen_inter_preimage hW0_open isOpen_Iio)
  let U_A : Set M := S.torusMap h₀ '' W_A
  have hUA_open : IsOpen U_A :=
    isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom h₀)
      (S.contMDiffOn_torusMap h₀) (S.bij_fderiv_torusMap h₀) hWA_open fun _ hw => (hW0_U0 (hWA_sub_W0 hw)).1
  let K_hide_euc : Set Euc4 := Metric.cthickening δ K_tor ∩ {w : Euc4 | (torusThickInvTheta w) 0 ≤ (1 / 2 : ℝ)}
  have hKhide_cpt : IsCompact K_hide_euc :=
    altCross_isCompact_inter_preimage hcth_cpt (hθ0_W0.mono hcth_sub_W0) isClosed_Iic
  let K_hide : Set M := S.torusMap h₀ '' K_hide_euc
  have hKhide_cl : IsClosed K_hide :=
    (hKhide_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap h₀).continuousOn.mono
      (inter_subset_left.trans (hcth_sub_W0.trans fun _ hw => (hW0_U0 hw).1)))).isClosed
  let U_B : Set M := K_hideᶜ
  have hUB_open : IsOpen U_B := hKhide_cl.isOpen_compl
  let V : Set M := U_A ∪ U_B
  have hV_open : IsOpen V := hUA_open.union hUB_open
  -- Check `crossShellExtCoreBody G ⊆ V`:
  have hKhide_disj_R : Disjoint K_hide R_fixed := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, ⟨hwc, hwθ⟩, rfl⟩ hR
    rcases hcth_sub_Wgood hwc with ⟨_, hgt⟩ | ⟨_, hnotR⟩
    · have hgt' : (1 / 2 : ℝ) < (torusThickInvTheta w) 0 := hgt
      have hwθ' : (torusThickInvTheta w) 0 ≤ 1 / 2 := hwθ
      linarith
    · exact hnotR hR
  have hV_sup : crossShellExtCoreBody G ⊆ V := by
    intro x hx
    by_cases hR : x ∈ R_fixed
    · exact Or.inr (Set.disjoint_right.mp hKhide_disj_R hR)
    · left
      -- `x ∈ crossShellExtCoreBody G \ R_fixed` forces `x = S.torusMap h₀ w` with `w ∈ K_tor` and `θ 0 < 3/4`:
      rcases hx with (hs1 | hs2a) | hs2b
      · exact (hR (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hs1)))))).elim
      · rcases mem_iUnion.mp hs2a with ⟨j, hj⟩
        by_cases hjj : j = j₀
        · subst hjj
          rw [S.thickening_eq] at hj
          rcases hj with hbase | htor
          · exact (hR (Or.inl (Or.inr hbase))).elim
          · rcases mem_iUnion.mp htor with ⟨h, hh⟩
            by_cases hhh : h = h₀
            · subst hhh
              rcases hh with ⟨w, hwK, rfl⟩
              have hlt : (torusThickInvTheta w) 0 < (3 / 4 : ℝ) := by
                by_contra hge
                exact hR (Or.inr ⟨w, ⟨hwK, le_of_not_gt hge⟩, rfl⟩)
              exact ⟨w, ⟨Metric.self_subset_thickening hδ_pos K_tor hwK, hlt⟩, rfl⟩
            · exact (hR (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨h, hhh⟩, hh⟩))))).elim
        · exact (hR (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hjj⟩, hj⟩))))))).elim
      · exact (hR (Or.inl (Or.inl (Or.inl (Or.inr hs2b))))).elim
  -- Define `π : C(V, BoundaryS1)` by `altCrossCrushS1 ∘ torusThickInvTheta ∘ inv` on `U_A` and `torusBaseE0` on `U_B`:
  have hθ_sph_UA : ∀ x ∈ U_A, torusThickInvTheta (inv x) ∈ BoundaryS1 := by
    rintro _ ⟨w, hw, rfl⟩
    have hwW0 : w ∈ W0 := hWA_sub_W0 hw
    rw [hleft w hwW0]
    have hdom : w ∈ torusThickOpenDom := (hW0_U0 hwW0).2
    rw [BoundaryS1, mem_sphere_zero_iff_norm]
    have hpos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith [hdom.1]
    change ‖‖(euc4ToEuc2Prod w).1‖⁻¹ • (euc4ToEuc2Prod w).1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hagree : ∀ x ∈ U_A ∩ U_B,
      altCrossCrushS1 (torusThickInvTheta (inv x)) = torusBaseE0 := by
    rintro _ ⟨⟨w, hwA, rfl⟩, hnotHide⟩
    have hwW0 : w ∈ W0 := hWA_sub_W0 hwA
    rw [hleft w hwW0]
    have hgt : (1 / 2 : ℝ) < (torusThickInvTheta w) 0 := by
      by_contra hle
      exact hnotHide ⟨w, ⟨Metric.thickening_subset_cthickening δ K_tor hwA.1, le_of_not_gt hle⟩, rfl⟩
    exact altCrossCrushS1_eq_baseE0 hgt.le
  let πRaw : M → Euc2 := fun x =>
    if x ∈ U_A then altCrossCrushS1 (torusThickInvTheta (inv x)) else torusBaseE0
  have hπ_sph : ∀ x ∈ V, πRaw x ∈ BoundaryS1 := by
    intro x hx
    unfold πRaw
    split_ifs with hA
    · exact altCrossCrushS1_mem_sphere (hθ_sph_UA x hA)
    · rw [BoundaryS1, mem_sphere_zero_iff_norm, torusBaseE0]
      have h1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by
        rw [euc2_norm_sq_expand]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)]
  have hπ_cont : ContinuousOn πRaw V := by
    have hUA_sub : U_A ⊆ S.torusMap h₀ '' W0 := image_mono hWA_sub_W0
    have hinv_UA : ContinuousOn inv U_A := hinv_cd.continuousOn.mono hUA_sub
    have hθ_UA : ContinuousOn (fun x => torusThickInvTheta (inv x)) U_A :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.comp hinv_UA
        (by rintro _ ⟨w, hw, rfl⟩; rw [hleft w (hWA_sub_W0 hw)]; exact (hW0_U0 (hWA_sub_W0 hw)).2)
    have hcontA : ContinuousOn πRaw U_A := by
      have h1 : ContinuousOn (fun x => altCrossCrushS1 (torusThickInvTheta (inv x))) U_A :=
        continuousOn_altCrossCrushS1.comp hθ_UA fun x hx => by
          have h1 := mem_sphere_zero_iff_norm.mp (hθ_sph_UA x hx)
          have hle := PiLp.norm_apply_le (torusThickInvTheta (inv x)) (0 : Fin 2)
          rw [Real.norm_eq_abs, h1] at hle
          exact (le_abs_self _).trans hle
      exact h1.congr fun x hx => by simp [πRaw, hx]
    have hcontB : ContinuousOn πRaw U_B := by
      refine (continuousOn_const (c := torusBaseE0)).congr fun x hx => ?_
      unfold πRaw
      split_ifs with hA
      · exact hagree x ⟨hA, hx⟩
      · rfl
    exact hcontA.union_of_isOpen hcontB hUA_open hUB_open
  let π : C(V, BoundaryS1) :=
    ⟨fun x => ⟨πRaw x.1, hπ_sph x.1 x.2⟩,
      Continuous.subtype_mk (hπ_cont.comp_continuous continuous_subtype_val fun x => x.2) _⟩
  refine ⟨V, hV_open, hV_sup, π, fun z => ?_⟩
  dsimp only
  let q : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
  have hq_mem : (height2CapBoundary G i₀).map q ∈ V :=
    hV_sup (height2CapBoundary_subset_crossShellExtCoreBody G i₀ ⟨q, rfl⟩)
  refine ⟨hq_mem, ?_⟩
  change πRaw ((height2CapBoundary G i₀).map q) = altCrossCrushS1 z.1
  have hcore_eq : (height2CapBoundary G i₀).map q = S.torusMap h₀ (torusBasisAMap q) :=
    S.basisA_eq h₀ q
  have hθ_val : torusThickInvTheta (torusBasisAMap q) = z.1 := by
    unfold torusBasisAMap
    have h1 := mem_sphere_zero_iff_norm.mp z.2
    have h2 : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, torusAntiE0]
      have hs : ‖(WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc2)]
    have h3 : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, torusBaseE0]
      have hs : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)]
    exact (torusThickInv_leftInverse h1 h2 h3).1
  have hbas_K : torusBasisAMap q ∈ K_tor := by
    have hsub := S.basisA_subset_bdry h₀ ⟨q, rfl⟩
    rcases hsub.1 with ⟨w, hw, hEq⟩
    have hEq' : S.torusMap h₀ w = S.torusMap h₀ (torusBasisAMap q) :=
      hEq.trans (S.basisA_eq h₀ q)
    -- `torusBasisAMap q ∈ modelPuncturedTorus4D`:
    have hmem_m : torusBasisAMap q ∈ modelPuncturedTorus4D := by
      unfold torusBasisAMap modelPuncturedTorus4D
      have hφ_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D, torusAntiE0]
        have hs : ‖(WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(-1 : ℝ), 0] : Euc2)]
      have hv_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
        rw [norm_rotAngle2D, torusBaseE0]
        have hs : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)]
      let φs : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr hφ_norm⟩
      let vs : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusBaseE0,
        mem_closedBall_zero_iff.mpr hv_norm⟩
      refine ⟨((z, φs), vs), ⟨?_, mem_univ _⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖(z : Euc2) - torusBaseE0‖ ^ 2 + ‖(φs : Euc2) - torusBaseE0‖ ^ 2
      have hq2 : (q.1.2 : Euc2) 0 = 0 := rfl
      have hφ_eq : (φs : Euc2) = torusAntiE0 := by
        dsimp only [φs]; rw [hq2, mul_zero]; ext m; fin_cases m <;> simp [rotAngle2D, torusAntiE0]
      have hd2 : ‖(φs : Euc2) - torusBaseE0‖ ^ 2 = 4 := by
        rw [hφ_eq, euc2_norm_sq_expand]; simp [torusAntiE0, torusBaseE0]; norm_num
      nlinarith [sq_nonneg ‖(z : Euc2) - torusBaseE0‖]
    exact hmem_m
  rw [hcore_eq]
  unfold πRaw
  split_ifs with hA
  · rw [hleft (torusBasisAMap q) (hKtor_W0 hbas_K), hθ_val]
  · have hge : (3 / 4 : ℝ) ≤ z.1 0 := by
      by_contra hlt
      exact hA ⟨torusBasisAMap q, ⟨Metric.self_subset_thickening hδ_pos K_tor hbas_K,
        show (torusThickInvTheta (torusBasisAMap q)) 0 < 3 / 4 by rw [hθ_val]; exact lt_of_not_ge hlt⟩, rfl⟩
    exact (altCrossCrushS1_eq_baseE0 (by linarith)).symm

/-- **Unconditional Refutation of `CrossShellEvenOnlyCoreSepHyp Q`
(`altCross_not_crossShellEvenOnlyCoreSepHyp`)**:
Whenever ANY grope `k : OG.κ` admits `SwarmSepSingleGropeBalancedCaps Q k`, instantiating
AGY #24's arbitrary-`Z_fix` seam `CrossShellEvenOnlyCoreSepHyp Q` with `E = {k}` and `Z_fix = Vᶜ`
forces a cap core inside `V`, contradicting `altCross_no_disk_extending_crushS1`! -/
theorem altCross_not_crossShellEvenOnlyCoreSepHyp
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
    ¬ CrossShellEvenOnlyCoreSepHyp Q := by
  intro hHyp
  obtain ⟨B_std, δ_std, Λ_std, hB_pw, hColBnd, hColEq⟩ :=
    B.exists_standardizedExtCollars hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int hBody_pw hlf
  obtain ⟨V, hV_open, hV_sup, π, hπ_bdy⟩ := altCross_exists_handle_S1_crush_open (G_W k)
  let j₀ : Fin (G_W k).stage1.toThickened.genus := ⟨0, (G_W k).stage1.genus_pos⟩
  let h₀ : Fin ((G_W k).stage2A j₀).toThickened.genus := ⟨0, ((G_W k).stage2A j₀).genus_pos⟩
  let i₀ : Height2CapIndex (G_W k) := ⟨.inl j₀, .inl h₀⟩
  let U_amb := altBdySingleGropeRoom Q k
  have hU_open : IsOpen U_amb := isOpen_altBdySingleGropeRoom Q hGW_sub hlf k
  have hU_ext : Disjoint U_amb OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx hE => hx.1.2 hE
  have hU_dual : ∀ l, Disjoint U_amb (range (Q.dual l).framing) :=
    altBdySingleGropeRoom_disjoint_dual Q k
  have hU_for : ∀ l, l ∉ ({k} : Set OG.κ) → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
    fun l hl => altBdySingleGropeRoom_disjoint_foreign_body Q hl
  have hU_core : ∀ k' ∈ ({k} : Set OG.κ), crossShellExtCoreBody (G_W k') ⊆ U_amb := by
    intro k' hk'; rw [mem_singleton_iff.mp hk']
    exact extCoreBody_subset_altBdySingleGropeRoom Q hN₀_disj hN₀_outer hN₀_other
      hGW_sub hGW_int hBody_pw k
  have hB_sub_U : ∀ i : Height2CapIndex (G_W k), range (B_std.cap i).disc.framing ⊆ U_amb := by
    intro i x hx
    have hx_int : x ∈ interior (N₀ k) := by
      rcases sepCap_range_subset_open_union_boundary (B_std.cap i) hx with hopen | hbdy
      · exact B_std.cap_open_int i hopen
      · exact extCoreBody_subset_interior_N0 hGW_int k (height2CapBoundary_subset_extCoreBody (G_W k) i hbdy)
    refine ⟨⟨hx_int, B_std.range_subset_obstacleWExt_compl hN₀_disj hN₀_outer hN₀_other hGW_sub i hx⟩, ?_⟩
    rintro (hD | hF)
    · rcases mem_iUnion.mp hD with ⟨l, hl⟩
      exact Set.disjoint_left.mp (B_std.cap_dual i l) hx hl
    · rcases mem_iUnion.mp hF with ⟨⟨l, hne⟩, hl⟩
      exact Set.disjoint_left.mp (B_std.cap_foreign_body i l hne.symm) hx hl
  let C_s : ∀ k' ∈ ({k} : Set OG.κ), ∀ i : Height2CapIndex (G_W k'),
      SmoothCap4D (height2CapBoundary (G_W k') i) := fun k' hk' =>
    (mem_singleton_iff.mp hk').symm ▸ B_std.cap
  let δ_s : ∀ k' ∈ ({k} : Set OG.κ), Height2CapIndex (G_W k') → ℝ := fun k' hk' =>
    (mem_singleton_iff.mp hk').symm ▸ δ_std
  let Λ_s : ∀ k' ∈ ({k} : Set OG.κ), Height2CapIndex (G_W k') → ℝ := fun k' hk' =>
    (mem_singleton_iff.mp hk').symm ▸ Λ_std
  obtain ⟨C', _, _, _, hZ_disj, _, _, _, _⟩ :=
    hHyp ({k} : Set OG.κ) (finite_singleton k) U_amb hU_open hU_ext hU_dual hU_for hU_core
      Vᶜ hV_open.isClosed_compl
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact Set.disjoint_compl_left_iff_subset.mpr hV_sup)
      C_s δ_s Λ_s
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact hColBnd)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact hColEq)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact hB_pw)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact hB_sub_U)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact B_std.cap_open_body)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact B_std.cap_sign)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact B_std.cap_finite)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact B_std.cap_no_triple)
      (fun k' hk' => by cases mem_singleton_iff.mp hk'; exact B_std.cap_balance)
  have hcore_V : range (C' k (mem_singleton k) i₀).disc.core ⊆ V :=
    Set.disjoint_compl_right_iff_subset.mp (hZ_disj k (mem_singleton k) i₀)
  let g : C(ClosedD2, BoundaryS1) :=
    π.comp ⟨fun u => ⟨(C' k (mem_singleton k) i₀).disc.core u, hcore_V ⟨u, rfl⟩⟩,
      (C' k (mem_singleton k) i₀).disc.core.continuous.subtype_mk fun u => hcore_V ⟨u, rfl⟩⟩
  refine altCross_no_disk_extending_crushS1 ⟨g, fun z => ?_⟩
  let q : attachingRegion := ⟨(⟨z.1, Metric.sphere_subset_closedBall z.2⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
  obtain ⟨hzV, hπz⟩ := hπ_bdy z
  have hmatch : (C' k (mem_singleton k) i₀).disc.core ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ =
      (height2CapBoundary (G_W k) i₀).map q :=
    (C' k (mem_singleton k) i₀).disc.agrees_boundary q
  have hsub : (⟨(C' k (mem_singleton k) i₀).disc.core ⟨z.1, Metric.sphere_subset_closedBall z.2⟩,
      hcore_V ⟨⟨z.1, Metric.sphere_subset_closedBall z.2⟩, rfl⟩⟩ : V) =
      ⟨(height2CapBoundary (G_W k) i₀).map q, hzV⟩ := Subtype.ext hmatch
  change (π ⟨(C' k (mem_singleton k) i₀).disc.core ⟨z.1, Metric.sphere_subset_closedBall z.2⟩, _⟩).1 = _
  rw [hsub]
  exact hπz

/-- **Unconditional Refutation of `CrossShellEvenOnlyBalancedSepHyp Q`**:
Direct corollary via `CrossShellEvenOnlyBalancedSepHyp → CrossShellEvenOnlyCoreSepHyp`. -/
theorem altCross_not_crossShellEvenOnlyBalancedSepHyp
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
    ¬ CrossShellEvenOnlyBalancedSepHyp Q := by
  intro hBal
  refine altCross_not_crossShellEvenOnlyCoreSepHyp Q hN₀_disj hN₀_outer hN₀_other
    hGW_sub hGW_int hBody_pw hlf k B ?_
  intro E hE_fin U_amb hU_open hU_ext hU_dual hU_foreign hU_coreBody Z_fix hZ_cl hZ_core
    C δ Λ hColBnd hColEq hC_within hC_sub hC_open_body hC_sign hC_fin hC_nt hC_bal
  obtain ⟨C', hC'_sub, hC'_body, hC'_pair, hC'_Z, hC'_sign, hC'_fin, hC'_nt, hC'_bal⟩ :=
    hBal E hE_fin U_amb hU_open hU_ext hU_dual hU_foreign hU_coreBody Z_fix hZ_cl hZ_core
      C δ Λ hColBnd hColEq hC_within hC_sub hC_open_body hC_sign hC_fin hC_nt hC_bal
  refine ⟨C', fun k' hk' i u hu => ⟨hC'_sub k' hk' i ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
      fun hb => by
        rcases mem_iUnion.mp hb with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hC'_body k' hk' i l)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hl⟩,
    fun k' hk' i => ⟨0, zero_lt_one, fun p _ hp => ⟨hC'_sub k' hk' i ⟨p, rfl⟩, fun hb => by
      rcases mem_iUnion.mp hb with ⟨l, hl⟩
      exact Set.disjoint_left.mp (hC'_body k' hk' i l) ⟨p, hp, rfl⟩ hl⟩⟩,
    hC'_pair, hC'_Z, hC'_sign, hC'_fin, hC'_nt, hC'_bal⟩

end EvenOnlySeamRefutation

/-! ## Part 3 — Formal Immersed-Dual & Crossing-Dual Collision Obstructions -/

section DualCollisionObstructions

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma altCross_sphereLocalParam_mem_S2 (y : SphereS2) (u : Euc2) :
    sphereLocalParam4D y u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · -- `sphereS2HemisphereMinusOriented u` is `sphereS2HemisphereMinus (u 0, -u 1)`
    have hnorm1 : ‖sphereS2HemisphereMinusOriented u‖ = 1 := by
      have hsq : ‖sphereS2HemisphereMinusOriented u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
          stereoDenom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
        have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        field_simp [hd.ne']; ring
      nlinarith [norm_nonneg (sphereS2HemisphereMinusOriented u)]
    exact mem_sphere_zero_iff_norm.mpr hnorm1

private lemma altCross_sphereLocalParam_at_coord (y : SphereS2) :
    sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := by
  have hnorm1 : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp y.2
    have hsq : ‖(y : Euc 3)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hy2
  · have hpos : 0 < 1 + y.1 2 := by linarith
    have hden_eq : 1 + (y.1 0 / (1 + y.1 2)) ^ 2 + (y.1 1 / (1 + y.1 2)) ^ 2 = 2 / (1 + y.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith
  · have hy2_neg : y.1 2 < 0 := not_le.mp hy2
    have hpos : 0 < 1 - y.1 2 := by linarith
    have hden_eq : 1 + (y.1 0 / (1 - y.1 2)) ^ 2 + (y.1 1 / (1 - y.1 2)) ^ 2 = 2 / (1 - y.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith

private lemma altCross_contMDiff_sphereLocalFramedMap4D {K : Set M}
    (S : CInfFramedSphere M K) (y : SphereS2) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D S y) := by
  have hparam : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D
    split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  exact S.contMDiff_extMap.comp
    (((hparam.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff).contMDiff)

/-- **General Transverse Framed-Sphere Parallel-Offset Collision Theorem
(`altCross_sphere_transverse_offset_hit`)**:
Whenever two `CInfFramedSphere`s `S₁, S₂` intersect transversely at `(x₁, x₂)`, EVERY sufficiently
small normal pushoff `fun s : SphereS2 => S₁.extMap (s.1, w)` (`‖w‖ < ε`) necessarily intersects
`range S₂.core`! -/
theorem altCross_sphere_transverse_offset_hit
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (S₁ : CInfFramedSphere M K₁) (S₂ : CInfFramedSphere M K₂)
    (x₁ x₂ : SphereS2)
    (hEq : S₁.core x₁ = S₂.core x₂)
    (hTr : manifoldTransverseSign4D orient (sphereLocalCoreMap4D S₁ x₁)
      (sphereLocalCoreMap4D S₂ x₂) (sphereLocalCoord4D x₁) (sphereLocalCoord4D x₂) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Euc2, ‖w‖ < ε →
      ¬ Disjoint ((fun s : SphereS2 => S₁.extMap (s.1, w)) '' Set.univ) (range S₂.core) := by
  have hEq0 : sphereLocalFramedMap4D S₁ x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, 0)) =
      sphereLocalFramedMap4D S₂ x₂ (euc2ProdToEuc4 (sphereLocalCoord4D x₂, 0)) := by
    change S₁.extMap (sphereLocalParam4D x₁ (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x₁, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x₁, 0))).2) =
      S₂.extMap (sphereLocalParam4D x₂ (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x₂, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x₂, 0))).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
      altCross_sphereLocalParam_at_coord x₁, altCross_sphereLocalParam_at_coord x₂,
      S₁.extMap_eq x₁ ⟨0, mem_closedBall_self zero_le_one⟩,
      S₂.extMap_eq x₂ ⟨0, mem_closedBall_self zero_le_one⟩]
    exact hEq
  have hTr0 : manifoldTransverseSign4D orient
      (fun u : Euc2 => sphereLocalFramedMap4D S₁ x₁ (euc2ProdToEuc4 (u, 0)))
      (fun u : Euc2 => sphereLocalFramedMap4D S₂ x₂ (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoord4D x₁) (sphereLocalCoord4D x₂) ≠ 0 := by
    have hf1 : (fun u : Euc2 => sphereLocalFramedMap4D S₁ x₁ (euc2ProdToEuc4 (u, 0))) =
        sphereLocalCoreMap4D S₁ x₁ := by
      funext u; unfold sphereLocalFramedMap4D sphereLocalCoreMap4D
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hf2 : (fun u : Euc2 => sphereLocalFramedMap4D S₂ x₂ (euc2ProdToEuc4 (u, 0))) =
        sphereLocalCoreMap4D S₂ x₂ := by
      funext u; unfold sphereLocalFramedMap4D sphereLocalCoreMap4D
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf1, hf2]
    exact hTr
  obtain ⟨_, ε, _, hε0, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
      (altCross_contMDiff_sphereLocalFramedMap4D S₁ x₁)
      (altCross_contMDiff_sphereLocalFramedMap4D S₂ x₂) hEq0 hTr0
  refine ⟨ε, hε0, fun w hw hDisj => ?_⟩
  obtain ⟨uv, _, _, huv_Eq, _, _⟩ :=
    hstab (fun _ => w) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hw, hε0⟩)
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; simp [hε0])
  let s₁ : SphereS2 := ⟨sphereLocalParam4D x₁ uv.1, altCross_sphereLocalParam_mem_S2 x₁ uv.1⟩
  let s₂ : SphereS2 := ⟨sphereLocalParam4D x₂ uv.2, altCross_sphereLocalParam_mem_S2 x₂ uv.2⟩
  have hhit : S₁.extMap (s₁.1, w) = S₂.core s₂ := by
    have h1 : sphereLocalFramedMap4D S₁ x₁ (euc2ProdToEuc4 (uv.1, w)) = S₁.extMap (s₁.1, w) := by
      unfold sphereLocalFramedMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : sphereLocalFramedMap4D S₂ x₂ (euc2ProdToEuc4 (uv.2, 0)) = S₂.core s₂ := by
      unfold sphereLocalFramedMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact S₂.extMap_eq s₂ ⟨0, mem_closedBall_self zero_le_one⟩
    exact h1.symm.trans (huv_Eq.trans h2)
  exact Set.disjoint_left.mp hDisj ⟨s₁, mem_univ s₁, rfl⟩ ⟨s₂, hhit.symm⟩

/-- **Formal Immersed-Dual Self-Collision Obstruction
(`altCross_immersedDual_collision_obstruction`)**:
If `Q.dual k` has ANY transverse self-double-point (`x₁ ≠ x₂`, `(Q.dual k).core x₁ = (Q.dual k).core x₂`),
then EVERY sufficiently small normal pushoff `(Q.dual k).extMap (·, w)` (`‖w‖ < ε`) intersects
`range (Q.dual k).framing` — directly obstructing parallel-dual root tubing under
`V3BalancedCoreCaps_v2.cap_dual`! -/
theorem altCross_immersedDual_collision_obstruction
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    (x₁ x₂ : SphereS2) (hEq : (Q.dual k).core x₁ = (Q.dual k).core x₂)
    (hTr : manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (Q.dual k) x₁)
      (sphereLocalCoreMap4D (Q.dual k) x₂) (sphereLocalCoord4D x₁) (sphereLocalCoord4D x₂) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Euc2, ‖w‖ < ε →
      ¬ Disjoint ((fun s : SphereS2 => (Q.dual k).extMap (s.1, w)) '' Set.univ)
        (range (Q.dual k).framing) := by
  obtain ⟨ε, hε0, hhit⟩ :=
    altCross_sphere_transverse_offset_hit P.orient (Q.dual k) (Q.dual k) x₁ x₂ hEq hTr
  exact ⟨ε, hε0, fun w hw hD => hhit w hw (hD.mono_right (by
    rintro _ ⟨s, rfl⟩; exact ⟨(s, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))⟩

/-- **Formal Crossing-Duals Collision Obstruction
(`altCross_crossingDuals_collision_obstruction`)**:
If `Q.dual k` and `Q.dual l` (`k ≠ l`) intersect transversely, then EVERY sufficiently small normal
pushoff `(Q.dual k).extMap (·, w)` (`‖w‖ < ε`) intersects `range (Q.dual l).framing` — directly
obstructing cross-grope parallel-dual root tubing under `V3BalancedCoreCaps_v2.cap_dual`! -/
theorem altCross_crossingDuals_collision_obstruction
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k l : OG.κ)
    (x₁ x₂ : SphereS2) (hEq : (Q.dual k).core x₁ = (Q.dual l).core x₂)
    (hTr : manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (Q.dual k) x₁)
      (sphereLocalCoreMap4D (Q.dual l) x₂) (sphereLocalCoord4D x₁) (sphereLocalCoord4D x₂) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Euc2, ‖w‖ < ε →
      ¬ Disjoint ((fun s : SphereS2 => (Q.dual k).extMap (s.1, w)) '' Set.univ)
        (range (Q.dual l).framing) := by
  obtain ⟨ε, hε0, hhit⟩ :=
    altCross_sphere_transverse_offset_hit P.orient (Q.dual k) (Q.dual l) x₁ x₂ hEq hTr
  exact ⟨ε, hε0, fun w hw hD => hhit w hw (hD.mono_right (by
    rintro _ ⟨s, rfl⟩; exact ⟨(s, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))⟩

end DualCollisionObstructions

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.altCross_no_disk_extending_crushS1
#print axioms Poincare4DModern.Core.altCross_exists_handle_S1_crush_open
#print axioms Poincare4DModern.Core.altCross_not_crossShellEvenOnlyCoreSepHyp
#print axioms Poincare4DModern.Core.altCross_not_crossShellEvenOnlyBalancedSepHyp
#print axioms Poincare4DModern.Core.altCross_sphere_transverse_offset_hit
#print axioms Poincare4DModern.Core.altCross_immersedDual_collision_obstruction
#print axioms Poincare4DModern.Core.altCross_crossingDuals_collision_obstruction
