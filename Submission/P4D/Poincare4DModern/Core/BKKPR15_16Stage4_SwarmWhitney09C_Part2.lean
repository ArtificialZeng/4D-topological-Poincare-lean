import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part1

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09C (Part 2) — Control-Diameter Margin, Radial Annulus-Paste Filling Discs & Coordinate-Free Stereographic `G'–G'` Core Fillings

Zero-singularity filling-disc upgrade and pre-Clifford `G'–G'` core filling engine for Frontier #2:

1. **Section 1 — Compact `HasControlDiameter` Margin & Radial Annulus-Paste Filling Disc**:
   - `swarmW09C_hasControlDiameter_margin`: extracts a uniform positive metric margin `δ_m > 0`
     around any compact set `C₀` satisfying strict `HasControlDiameter r ε C₀`.
   - `swarmW09C_compact_disjoint_closed_margin`: extracts `δ_o > 0` separating compact `C₀` from
     any disjoint closed obstacle `Obs`.
   - `swarmW09C_paste_annulus_fillingDisc`: glues `D₀ : C(ClosedD2, M)` (boundary `γ₀`) with a
     loop homotopy `H : Icc 0 1 × BoundaryS1 → M` (`γ₀ ≃ γ₁`) into a filling disc `D₁` for `γ₁`
     with `Set.range D₁ ⊆ Set.range D₀ ∪ Set.range H`.
   - `swarmW09C_twoPathLoop` & `swarmW09C_loopHomotopy_of_upper_lower`: glues upper/lower paths and
     path homotopies matching `whitneySegLoop` verbatim.
   - `swarmW09C_upgrade_fillingDisc_of_homotopies`: upgrades ANY core filling disc `D₀` (avoiding
     closed `Obs` with `HasControlDiameter r η_fill (range D₀)`) to a filling disc `D₁` for a
     nearby `whitneySegLoop` via moving-endpoint chart homotopies, preserving BOTH
     `Disjoint (range D₁) Obs` AND `HasControlDiameter r η_fill (range D₁)`.
2. **Section 2 — Coordinate-Free `S² \ {u₀}` Stereographic Segments & `G'–G'` Core Filling Discs**:
   - `swarmW09C_stereoProj u₀ y = (y - ⟨y, u₀⟩ u₀) / (1 - ⟨y, u₀⟩)` and inverse
     `swarmW09C_stereoInv u₀ p = (2 p + (‖p‖² - 1) u₀) / (1 + ‖p‖²)`.
   - **Zero discontinuity on all of `S²`** (including `u₀ = northPoleS2`!), jointly continuous in
     `(u₀, a, b, t)` on `a ≠ u₀ ∧ b ≠ u₀`.
   - **`swarmW09C_sphereReflectTo_hemiMinus_seg_eq`**: proves that straight Euclidean segments
     under `SwarmW09CentralPipeStep.eq_inner` (`sphereReflectTo u₀ ∘ sphereS2HemisphereMinus`)
     are **pointwise identical** to `swarmW09C_stereoSeg u₀ a b t`!
   - **`swarmW09C_exists_G'_core_fillingDiscs`**: constructs opposite-sign involutions `inv_ne` /
     `inv_self` and a **locally finite** family of `η_fill`-controlled stereographic core filling
     discs `D_core` in `M \ S.obstacleWExt` via `09A`'s `swarmW09_exists_G'_fillingDiscs_lf`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Compact `HasControlDiameter` Margin & Radial Annulus-Paste Filling Disc -/

section AnnulusPasteAndMargin

variable {M : Type} [MetricSpace M]

/-- Uniform positive metric margin around a compact set satisfying strict `HasControlDiameter`. -/
theorem swarmW09C_hasControlDiameter_margin
    {r : M → HalfLine} (hr : Continuous r) (ε : ControlRadius)
    {C₀ : Set M} (hC₀_cpt : IsCompact C₀) (hC₀_diam : HasControlDiameter r ε C₀) :
    ∃ δ_m : ℝ, 0 < δ_m ∧
      ∀ C₁ : Set M, (∀ x ∈ C₁, ∃ y ∈ C₀, dist x y < δ_m) →
        HasControlDiameter r ε C₁ := by
  classical
  by_cases hne : C₀.Nonempty
  · let gap : M × M → ℝ := fun p => ε (r p.1) - dist (r p.1) (r p.2)
    have hgap_cont : Continuous gap :=
      (ε.continuous_toFun.comp (hr.comp continuous_fst)).sub
        ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
    obtain ⟨p₀, hp₀, hp₀_min⟩ := (hC₀_cpt.prod hC₀_cpt).exists_isMinOn (hne.prod hne)
      hgap_cont.continuousOn
    set m : ℝ := gap p₀
    have hm_pos : 0 < m := sub_pos.mpr (hC₀_diam p₀.1 hp₀.1 p₀.2 hp₀.2)
    have hpt : ∀ x ∈ C₀, ∃ δx : ℝ, 0 < δx ∧
        ∀ x' : M, dist x' x < δx →
          dist (r x') (r x) < m / 6 ∧ |ε (r x') - ε (r x)| < m / 6 := by
      intro x _
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hr.continuousAt (m / 6) (by positivity)
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp
        (ε.continuous_toFun.comp hr).continuousAt (m / 6) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x' hx' => ⟨h₁ (lt_of_lt_of_le hx' (min_le_left _ _)), ?_⟩⟩
      simpa [Real.dist_eq] using h₂ (lt_of_lt_of_le hx' (min_le_right _ _))
    choose δx hδx_pos hδx_spec using fun x : C₀ => hpt x.1 x.2
    obtain ⟨t, ht_cov⟩ := hC₀_cpt.elim_finite_subcover
      (fun x : C₀ => Metric.ball x.1 (δx x / 2))
      (fun _ => Metric.isOpen_ball)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hδx_pos ⟨y, hy⟩))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨b, hbt, _⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
      exact ⟨b, hbt⟩
    let δ_m : ℝ := t.inf' ht_ne (fun x => δx x / 2)
    have hδm_pos : 0 < δ_m :=
      (Finset.lt_inf'_iff ht_ne).mpr fun x _ => half_pos (hδx_pos x)
    refine ⟨δ_m, hδm_pos, fun C₁ hclose x₁ hx₁ x₂ hx₂ => ?_⟩
    obtain ⟨y₁, hy₁, hxy₁⟩ := hclose x₁ hx₁
    obtain ⟨y₂, hy₂, hxy₂⟩ := hclose x₂ hx₂
    obtain ⟨b₁, hb₁, hyb₁⟩ := Set.mem_iUnion₂.mp (ht_cov hy₁)
    obtain ⟨b₂, hb₂, hyb₂⟩ := Set.mem_iUnion₂.mp (ht_cov hy₂)
    have hδ₁_le : δ_m ≤ δx b₁ / 2 := Finset.inf'_le (fun x => δx x / 2) hb₁
    have hδ₂_le : δ_m ≤ δx b₂ / 2 := Finset.inf'_le (fun x => δx x / 2) hb₂
    have hx₁b₁ : dist x₁ b₁.1 < δx b₁ :=
      (dist_triangle x₁ y₁ b₁.1).trans_lt (by linarith [Metric.mem_ball.mp hyb₁])
    have hy₁b₁ : dist y₁ b₁.1 < δx b₁ := by linarith [Metric.mem_ball.mp hyb₁, hδx_pos b₁]
    have hx₂b₂ : dist x₂ b₂.1 < δx b₂ :=
      (dist_triangle x₂ y₂ b₂.1).trans_lt (by linarith [Metric.mem_ball.mp hyb₂])
    have hy₂b₂ : dist y₂ b₂.1 < δx b₂ := by linarith [Metric.mem_ball.mp hyb₂, hδx_pos b₂]
    have hr₁ : dist (r x₁) (r y₁) < m / 3 := by
      calc dist (r x₁) (r y₁) ≤ dist (r x₁) (r b₁.1) + dist (r b₁.1) (r y₁) := dist_triangle _ _ _
        _ = dist (r x₁) (r b₁.1) + dist (r y₁) (r b₁.1) := by rw [dist_comm (r b₁.1)]
        _ < m / 6 + m / 6 := add_lt_add (hδx_spec b₁ x₁ hx₁b₁).1 (hδx_spec b₁ y₁ hy₁b₁).1
        _ = m / 3 := by ring
    have hr₂ : dist (r y₂) (r x₂) < m / 3 := by
      calc dist (r y₂) (r x₂) ≤ dist (r y₂) (r b₂.1) + dist (r b₂.1) (r x₂) := dist_triangle _ _ _
        _ = dist (r y₂) (r b₂.1) + dist (r x₂) (r b₂.1) := by rw [dist_comm (r b₂.1)]
        _ < m / 6 + m / 6 := add_lt_add (hδx_spec b₂ y₂ hy₂b₂).1 (hδx_spec b₂ x₂ hx₂b₂).1
        _ = m / 3 := by ring
    have hε₁ : |ε (r x₁) - ε (r y₁)| < m / 3 := by
      have := abs_sub_le (ε (r x₁)) (ε (r b₁.1)) (ε (r y₁))
      rw [abs_sub_comm (ε (r b₁.1))] at this
      linarith [(hδx_spec b₁ x₁ hx₁b₁).2, (hδx_spec b₁ y₁ hy₁b₁).2]
    have hgap_y : m ≤ ε (r y₁) - dist (r y₁) (r y₂) := hp₀_min (Set.mk_mem_prod hy₁ hy₂)
    have hd_tri : dist (r x₁) (r x₂) ≤ dist (r x₁) (r y₁) + dist (r y₁) (r y₂) + dist (r y₂) (r x₂) :=
      (dist_triangle (r x₁) (r y₂) (r x₂)).trans (add_le_add_left (dist_triangle _ _ _) _)
    have hε_lo := (abs_lt.mp hε₁).1
    linarith
  · refine ⟨1, zero_lt_one, fun C₁ hclose x₁ hx₁ => ?_⟩
    obtain ⟨y₁, hy₁, _⟩ := hclose x₁ hx₁
    exact False.elim (hne ⟨y₁, hy₁⟩)

/-- Uniform positive metric distance from a compact set `C₀` to any disjoint closed set `Obs`. -/
theorem swarmW09C_compact_disjoint_closed_margin
    {C₀ Obs : Set M} (hC₀_cpt : IsCompact C₀) (hObs_cl : IsClosed Obs)
    (hdisj : Disjoint C₀ Obs) :
    ∃ δ_o : ℝ, 0 < δ_o ∧
      ∀ x : M, (∃ y ∈ C₀, dist x y < δ_o) → x ∉ Obs := by
  classical
  have hpt : ∀ y ∈ C₀, ∃ r_y : ℝ, 0 < r_y ∧ Metric.ball y r_y ⊆ Obsᶜ := fun y hy =>
    Metric.isOpen_iff.mp hObs_cl.isOpen_compl y (Set.disjoint_left.mp hdisj hy)
  choose ry hry_pos hry_sub using fun y : C₀ => hpt y.1 y.2
  obtain ⟨t, ht_cov⟩ := hC₀_cpt.elim_finite_subcover
    (fun y : C₀ => Metric.ball y.1 (ry y / 2))
    (fun _ => Metric.isOpen_ball)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hry_pos ⟨y, hy⟩))⟩)
  by_cases ht_ne : t.Nonempty
  · let δ_o := t.inf' ht_ne (fun y => ry y / 2)
    refine ⟨δ_o, (Finset.lt_inf'_iff ht_ne).mpr fun y _ => half_pos (hry_pos y), ?_⟩
    rintro x ⟨y, hy, hxy⟩
    obtain ⟨b, hbt, hyb⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    have hle : δ_o ≤ ry b / 2 := Finset.inf'_le (fun y => ry y / 2) hbt
    have hxb : x ∈ Metric.ball b.1 (ry b) := by
      rw [Metric.mem_ball]
      exact (dist_triangle x y b.1).trans_lt (by linarith [Metric.mem_ball.mp hyb])
    exact hry_sub b hxb
  · refine ⟨1, zero_lt_one, fun x ⟨y, hy, _⟩ => ?_⟩
    obtain ⟨b, hbt, _⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    exact False.elim (ht_ne ⟨b, hbt⟩)

/-- **Radial Annulus-Paste Filling Disc**: pastes a continuous loop homotopy
`H : Icc 0 1 × BoundaryS1 → M` from `γ₀` to `γ₁` around the boundary of `D₀ : C(ClosedD2, M)`. -/
def swarmW09C_paste_annulus_fillingDisc
    (D₀ : C(ClosedD2, M)) (γ₀ γ₁ : C(BoundaryS1, M))
    (hD₀ : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = γ₀ z)
    (H : C(Set.Icc (0 : ℝ) 1 × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) = γ₀ z)
    (hH1 : ∀ z : BoundaryS1, H (⟨1, right_mem_Icc.mpr zero_le_one⟩, z) = γ₁ z) :
    {D₁ : C(ClosedD2, M) //
      (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = γ₁ z) ∧
      Set.range D₁ ⊆ Set.range D₀ ∪ Set.range H} := by
  let scaleIn : ClosedD2 → ClosedD2 := fun u =>
    if h : ‖(u : Euc 2)‖ ≤ 1 / 2 then
      ⟨(2 : ℝ) • (u : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩
    else
      ⟨(‖(u : Euc 2)‖⁻¹) • (u : Euc 2), by
        have hpos : 0 < ‖(u : Euc 2)‖ := by linarith [not_le.mp h]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
  have hIn_cont : Continuous scaleIn := by
    have hcont1 : Continuous (fun u : ClosedD2 => (2 : ℝ) • (u : Euc 2)) :=
      Continuous.smul (continuous_const (y := (2 : ℝ))) continuous_subtype_val
    have hcont2 : ContinuousOn (fun u : ClosedD2 => (‖(u : Euc 2)‖⁻¹) • (u : Euc 2))
        {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} :=
      ContinuousOn.smul
        ((continuous_subtype_val.norm.continuousOn).inv₀ fun u hu => by
          have h12 : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu; linarith)
        (continuous_subtype_val.continuousOn)
    refine Continuous.subtype_mk ?_ _
    have hcl1 : IsClosed {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ)} :=
      isClosed_le continuous_subtype_val.norm continuous_const
    have hcl2 : IsClosed {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} :=
      isClosed_le continuous_const continuous_subtype_val.norm
    have hcov : {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ)} ∪
        {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} = Set.univ := by
      ext u; simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · refine hcont1.continuousOn.congr fun u hu => ?_
      have hu' : ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ) := hu
      exact congrArg Subtype.val (dite_eq_left (t := fun _ => _) (e := fun _ => _) hu')
    · refine hcont2.congr fun u hu => ?_
      have hu' : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu
      by_cases hle : ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ)
      · have heq : ‖(u : Euc 2)‖ = 1 / 2 := le_antisymm hle hu'
        have h1 : (scaleIn u : Euc 2) = (2 : ℝ) • (u : Euc 2) :=
          congrArg Subtype.val (dite_eq_left (t := fun _ => _) (e := fun _ => _) hle)
        change (scaleIn u : Euc 2) = ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
        rw [h1, heq]; norm_num
      · exact congrArg Subtype.val (dite_eq_right (t := fun _ => _) (e := fun _ => _) hle)
  let annCoord : {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} →
      Set.Icc (0 : ℝ) 1 × BoundaryS1 := fun u =>
    (⟨2 * ‖(u.1 : Euc 2)‖ - 1,
      ⟨by have h12 : (1 / 2 : ℝ) ≤ ‖(u.1 : Euc 2)‖ := u.2; linarith,
       by have := mem_closedBall_zero_iff.mp u.1.2; linarith⟩⟩,
     ⟨‖(u.1 : Euc 2)‖⁻¹ • (u.1 : Euc 2), by
      have h12 : (1 / 2 : ℝ) ≤ ‖(u.1 : Euc 2)‖ := u.2
      have hpos : 0 < ‖(u.1 : Euc 2)‖ := by linarith
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩)
  have hAnn_cont : Continuous annCoord := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val).norm).sub
        continuous_const
    · refine Continuous.subtype_mk ?_ _
      exact Continuous.smul
        (((continuous_subtype_val.comp continuous_subtype_val).norm).inv₀ fun u => by
          have h12 : (1 / 2 : ℝ) ≤ ‖(u.1 : Euc 2)‖ := u.2
          exact ne_of_gt (lt_of_lt_of_le (by norm_num) h12))
        (continuous_subtype_val.comp continuous_subtype_val)
  let f : ClosedD2 → M := fun u =>
    if h : ‖(u : Euc 2)‖ ≤ 1 / 2 then D₀ (scaleIn u)
    else H (annCoord ⟨u, (not_le.mp h).le⟩)
  have hf_cont : Continuous f := by
    have hcl1 : IsClosed {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ)} :=
      isClosed_le continuous_subtype_val.norm continuous_const
    have hcl2 : IsClosed {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} :=
      isClosed_le continuous_const continuous_subtype_val.norm
    have hcov : {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ)} ∪
        {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} = Set.univ := by
      ext u; simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · refine (D₀.continuous.comp hIn_cont).continuousOn.congr fun u hu => ?_
      have hu' : ‖(u : Euc 2)‖ ≤ (1 / 2 : ℝ) := hu
      dsimp only [f]; rw [dite_eq_left hu']; rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : Set.domRestrict {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} f = H ∘ annCoord := by
        ext ⟨u, hu⟩
        change f u = H (annCoord ⟨u, hu⟩)
        dsimp only [f]
        split_ifs with hle
        · have hu' : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu
          have hnorm : ‖(u : Euc 2)‖ = 1 / 2 := le_antisymm hle hu'
          let z : BoundaryS1 := ⟨‖(u : Euc 2)‖⁻¹ • (u : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by rw [hnorm]; norm_num),
              hnorm]; norm_num⟩
          have hsc : scaleIn u = boundaryS1ToD2 z := Subtype.ext (by
            dsimp only [scaleIn]; rw [dite_eq_left hle]
            change (2 : ℝ) • (u : Euc 2) = ‖(u : Euc 2)‖⁻¹ • (u : Euc 2)
            rw [hnorm]; norm_num)
          have hann : annCoord ⟨u, hu⟩ = (⟨0, left_mem_Icc.mpr zero_le_one⟩, z) :=
            Prod.ext (Subtype.ext (by change 2 * ‖(u : Euc 2)‖ - 1 = 0; rw [hnorm]; norm_num)) rfl
          rw [hsc, hD₀ z, hann, hH0 z]
        · rfl
      rw [hEq]; exact H.continuous.comp hAnn_cont
  refine ⟨⟨f, hf_cont⟩, ?_, ?_⟩
  · intro z
    have hz1 : ‖(boundaryS1ToD2 z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ (1 / 2 : ℝ) := by linarith
    change f (boundaryS1ToD2 z) = γ₁ z
    dsimp only [f]; rw [dite_eq_right hnot]
    have hann : annCoord ⟨boundaryS1ToD2 z, (not_le.mp hnot).le⟩ =
        (⟨1, right_mem_Icc.mpr zero_le_one⟩, z) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change 2 * ‖(boundaryS1ToD2 z : Euc 2)‖ - 1 = 1; rw [hz1]; norm_num
      · change ‖(boundaryS1ToD2 z : Euc 2)‖⁻¹ • (boundaryS1ToD2 z : Euc 2) = z.1
        rw [hz1, inv_one, one_smul]; rfl
    rw [hann, hH1 z]
  · rintro _ ⟨u, rfl⟩
    change f u ∈ _
    dsimp only [f]
    split_ifs with hle
    · exact Or.inl ⟨scaleIn u, rfl⟩
    · exact Or.inr ⟨annCoord ⟨u, (not_le.mp hle).le⟩, rfl⟩

/-- Canonical continuous loop `BoundaryS1 → M` from upper path `α` and lower path `β` on `Icc 0 1`
matching `whitneySegLoop` verbatim. -/
def swarmW09C_twoPathLoop
    (α β : C(Set.Icc (0 : ℝ) 1, M))
    (h0 : α ⟨0, left_mem_Icc.mpr zero_le_one⟩ = β ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (h1 : α ⟨1, right_mem_Icc.mpr zero_le_one⟩ = β ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    C(BoundaryS1, M) := by
  let tParam : BoundaryS1 → Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨(1 - (z : Euc 2) 0) / 2, by
      have h0b : |(z : Euc 2) 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using
          PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
      have := abs_le.mp h0b
      exact ⟨by linarith, by linarith⟩⟩
  have ht_cont : Continuous tParam := Continuous.subtype_mk
    ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_subtype_val)).div_const 2) _
  refine ⟨fun z => if (0 : ℝ) ≤ (z : Euc 2) 1 then α (tParam z) else β (tParam z), ?_⟩
  refine Continuous.if_le (α.continuous.comp ht_cont) (β.continuous.comp ht_cont)
    continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val) ?_
  intro z hz
  have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz]
  rcases sq_eq_one_iff.mp h0sq with hpos | hneg
  · have ht0 : tParam z = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by simp [tParam, hpos])
    rw [ht0, h0]
  · have ht1 : tParam z = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by simp [tParam, hneg])
    rw [ht1, h1]

lemma swarmW09C_twoPathLoop_range_subset
    (α β : C(Set.Icc (0 : ℝ) 1, M))
    (h0 : α ⟨0, left_mem_Icc.mpr zero_le_one⟩ = β ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (h1 : α ⟨1, right_mem_Icc.mpr zero_le_one⟩ = β ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    Set.range (swarmW09C_twoPathLoop α β h0 h1) ⊆ Set.range α ∪ Set.range β := by
  rintro _ ⟨z, rfl⟩
  dsimp only [swarmW09C_twoPathLoop, ContinuousMap.coe_mk]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- Glues upper and lower continuous path homotopies `H_up, H_dn : Icc 0 1 × Icc 0 1 → M` with
matching (possibly moving!) left and right edges into a continuous loop homotopy on `BoundaryS1`. -/
def swarmW09C_loopHomotopy_of_upper_lower
    (H_up H_dn : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M))
    (hLeft : ∀ s : Set.Icc (0 : ℝ) 1,
      H_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = H_dn (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩))
    (hRight : ∀ s : Set.Icc (0 : ℝ) 1,
      H_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = H_dn (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) :
    C(Set.Icc (0 : ℝ) 1 × BoundaryS1, M) := by
  let tParam : BoundaryS1 → Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨(1 - (z : Euc 2) 0) / 2, by
      have h0b : |(z : Euc 2) 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using
          PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
      have := abs_le.mp h0b
      exact ⟨by linarith, by linarith⟩⟩
  have ht_cont : Continuous tParam := Continuous.subtype_mk
    ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      continuous_subtype_val)).div_const 2) _
  refine ⟨fun p => if (0 : ℝ) ≤ (p.2 : Euc 2) 1 then H_up (p.1, tParam p.2) else H_dn (p.1, tParam p.2), ?_⟩
  refine Continuous.if_le
    (H_up.continuous.comp (continuous_fst.prodMk (ht_cont.comp continuous_snd)))
    (H_dn.continuous.comp (continuous_fst.prodMk (ht_cont.comp continuous_snd)))
    continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)) ?_
  intro p hp
  have hsq : ((p.2 : Euc 2) 0) ^ 2 + ((p.2 : Euc 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (p.2 : Euc 2)
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp p.2.2] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h0sq : ((p.2 : Euc 2) 0) ^ 2 = 1 := by nlinarith [hp]
  rcases sq_eq_one_iff.mp h0sq with hpos | hneg
  · have ht0 : tParam p.2 = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by simp [tParam, hpos])
    rw [ht0, hLeft p.1]
  · have ht1 : tParam p.2 = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by simp [tParam, hneg])
    rw [ht1, hRight p.1]

/-- Triple-pad reparametrization `τ(t) = clamp_{0,1}(3t - 1)` sending `[0, 1/3] ↦ 0`,
`[1/3, 2/3] ↦ [0, 1]`, `[2/3, 1] ↦ 1`. -/
def swarmW09C_tripleTau (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 (3 * t.1 - 1)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma swarmW09C_tripleTau_cont : Continuous swarmW09C_tripleTau :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _

private lemma swarmW09C_tripleTau_eq_zero {t : Set.Icc (0 : ℝ) 1} (ht : t.1 ≤ 1 / 3) :
    swarmW09C_tripleTau t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
  dsimp only [swarmW09C_tripleTau]
  rw [min_eq_right (by linarith : 3 * t.1 - 1 ≤ 1), max_eq_left (by linarith : 3 * t.1 - 1 ≤ 0)])

private lemma swarmW09C_tripleTau_eq_one {t : Set.Icc (0 : ℝ) 1} (ht : 2 / 3 ≤ t.1) :
    swarmW09C_tripleTau t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by
  dsimp only [swarmW09C_tripleTau]
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3 * t.1 - 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)])

/-- Adjusts any continuous path homotopy `K : Icc 0 1 × Icc 0 1 → M` (whose endpoints stay inside
Euclidean chart balls around `y₁, y₂`) so that its left edge equals `c₁ ∘ tripleTau` and its right
edge equals `c₂ ∘ tripleTau`, while keeping the top `K(0, ·)` and bottom `K(1, ·)` **verbatim**! -/
theorem swarmW09C_exists_sideHomotopy_movingEndpoints
    [ChartedSpace Euc4 M]
    (K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M))
    (c₁ c₂ : C(Set.Icc (0 : ℝ) 1, M))
    (hc₁0 : c₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      K (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩))
    (hc₁1 : c₁ ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
      K (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩))
    (hc₂0 : c₂ ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      K (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩))
    (hc₂1 : c₂ ⟨1, right_mem_Icc.mpr zero_le_one⟩ =
      K (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩))
    {ρ₁ ρ₂ : ℝ} (e₁ e₂ : OpenPartialHomeomorph M Euc4) (y₁ y₂ : Euc4)
    (htgt₁ : Metric.ball y₁ ρ₁ ⊆ e₁.target) (htgt₂ : Metric.ball y₂ ρ₂ ⊆ e₂.target)
    (hK₁ : ∀ s, K (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∈ e₁.source ∧
      e₁ (K (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) ∈ Metric.ball y₁ ρ₁)
    (hc₁_in : ∀ s, c₁ s ∈ e₁.source ∧ e₁ (c₁ s) ∈ Metric.ball y₁ ρ₁)
    (hK₂ : ∀ s, K (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) ∈ e₂.source ∧
      e₂ (K (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) ∈ Metric.ball y₂ ρ₂)
    (hc₂_in : ∀ s, c₂ s ∈ e₂.source ∧ e₂ (c₂ s) ∈ Metric.ball y₂ ρ₂) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t, H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = K (⟨0, left_mem_Icc.mpr zero_le_one⟩, t)) ∧
      (∀ t, H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = K (⟨1, right_mem_Icc.mpr zero_le_one⟩, t)) ∧
      (∀ s, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = c₁ (swarmW09C_tripleTau s)) ∧
      (∀ s, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = c₂ (swarmW09C_tripleTau s)) ∧
      Set.range H ⊆ Set.range K ∪ e₁.symm '' Metric.ball y₁ ρ₁ ∪ e₂.symm '' Metric.ball y₂ ρ₂ := by
  have hconv : ∀ (y a b : Euc4) (ρ u : ℝ), a ∈ Metric.ball y ρ → b ∈ Metric.ball y ρ →
      0 ≤ u → u ≤ 1 → (1 - u) • a + u • b ∈ Metric.ball y ρ := fun y a b ρ u ha hb hu0 hu1 => by
    rw [Metric.mem_ball, dist_eq_norm] at ha hb ⊢
    have hEq : (1 - u) • a + u • b - y = (1 - u) • (a - y) + u • (b - y) := by
      rw [smul_sub, smul_sub]; module
    rw [hEq]
    calc ‖(1 - u) • (a - y) + u • (b - y)‖
        ≤ ‖(1 - u) • (a - y)‖ + ‖u • (b - y)‖ := norm_add_le _ _
      _ = (1 - u) * ‖a - y‖ + u * ‖b - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
      _ < (1 - u) * ρ + u * ρ := by
          by_cases hz : u = 0
          · subst hz; linarith
          · have hup : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hz); nlinarith
      _ = ρ := by ring
  let clamp01 : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcl_cont : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  have hcl_01 : ∀ x, 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let uL : Set.Icc (0 : ℝ) 1 → ℝ := fun t => clamp01 (3 * t.1)
  let uR : Set.Icc (0 : ℝ) 1 → ℝ := fun t => clamp01 (3 * t.1 - 2)
  let segL : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Euc4 := fun p =>
    (1 - uL p.2) • e₁ (c₁ p.1) + uL p.2 • e₁ (K (p.1, ⟨0, left_mem_Icc.mpr zero_le_one⟩))
  let segR : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Euc4 := fun p =>
    (1 - uR p.2) • e₂ (K (p.1, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) + uR p.2 • e₂ (c₂ p.1)
  have hsegL_mem : ∀ p, segL p ∈ Metric.ball y₁ ρ₁ := fun p =>
    hconv y₁ _ _ ρ₁ (uL p.2) (hc₁_in p.1).2 (hK₁ p.1).2 (hcl_01 _).1 (hcl_01 _).2
  have hsegR_mem : ∀ p, segR p ∈ Metric.ball y₂ ρ₂ := fun p =>
    hconv y₂ _ _ ρ₂ (uR p.2) (hK₂ p.1).2 (hc₂_in p.1).2 (hcl_01 _).1 (hcl_01 _).2
  have he1c1 : Continuous (fun s => e₁ (c₁ s)) :=
    e₁.continuousOn.comp_continuous c₁.continuous fun s => (hc₁_in s).1
  have he1K1 : Continuous (fun s => e₁ (K (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩))) :=
    e₁.continuousOn.comp_continuous (K.continuous.comp (continuous_id.prodMk continuous_const))
      fun s => (hK₁ s).1
  have he2c2 : Continuous (fun s => e₂ (c₂ s)) :=
    e₂.continuousOn.comp_continuous c₂.continuous fun s => (hc₂_in s).1
  have he2K2 : Continuous (fun s => e₂ (K (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩))) :=
    e₂.continuousOn.comp_continuous (K.continuous.comp (continuous_id.prodMk continuous_const))
      fun s => (hK₂ s).1
  have hfL_cont : Continuous (fun p => e₁.symm (segL p)) :=
    e₁.continuousOn_symm.comp_continuous
      (((continuous_const.sub (hcl_cont.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).smul
        (he1c1.comp continuous_fst)).add
        ((hcl_cont.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
          (he1K1.comp continuous_fst)))
      (fun p => htgt₁ (hsegL_mem p))
  have hfR_cont : Continuous (fun p => e₂.symm (segR p)) :=
    e₂.continuousOn_symm.comp_continuous
      (((continuous_const.sub (hcl_cont.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))).smul
        (he2K2.comp continuous_fst)).add
        ((hcl_cont.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)).smul
          (he2c2.comp continuous_fst)))
      (fun p => htgt₂ (hsegR_mem p))
  let H_mid_fn : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p =>
    if p.2.1 ≤ (1 / 3 : ℝ) then e₁.symm (segL p)
    else if p.2.1 ≤ (2 / 3 : ℝ) then K (p.1, swarmW09C_tripleTau p.2)
    else e₂.symm (segR p)
  have hHmid_cont : Continuous H_mid_fn := by
    refine Continuous.if_le hfL_cont ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · refine Continuous.if_le
        (K.continuous.comp (continuous_fst.prodMk (swarmW09C_tripleTau_cont.comp continuous_snd)))
        hfR_cont (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      intro p hp
      have ht1 : swarmW09C_tripleTau p.2 = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
        swarmW09C_tripleTau_eq_one (le_of_eq hp.symm)
      have hu0 : uR p.2 = 0 := by simp [uR, clamp01, hp]; norm_num
      have hsR : segR p = e₂ (K (p.1, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) := by simp [segR, hu0]
      rw [ht1, hsR, e₂.left_inv (hK₂ p.1).1]
    · intro p hp
      rw [ite_eq_left (by linarith : p.2.1 ≤ (2 / 3 : ℝ))]
      have ht0 : swarmW09C_tripleTau p.2 = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
        swarmW09C_tripleTau_eq_zero (le_of_eq hp)
      have hu1 : uL p.2 = 1 := by
        dsimp only [uL, clamp01]; rw [hp]; norm_num
      have hsL : segL p = e₁ (K (p.1, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) := by simp [segL, hu1]
      rw [ht0, hsL, e₁.left_inv (hK₁ p.1).1]
  let sTop (s t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
    ⟨(1 - uL s) * t.1 + uL s * (swarmW09C_tripleTau t).1,
      ⟨by nlinarith [(hcl_01 (3 * s.1)).1, (hcl_01 (3 * s.1)).2, t.2.1, (swarmW09C_tripleTau t).2.1],
       by nlinarith [(hcl_01 (3 * s.1)).1, (hcl_01 (3 * s.1)).2, t.2.2, (swarmW09C_tripleTau t).2.2]⟩⟩
  let sBot (s t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
    ⟨(1 - uR s) * (swarmW09C_tripleTau t).1 + uR s * t.1,
      ⟨by nlinarith [(hcl_01 (3 * s.1 - 2)).1, (hcl_01 (3 * s.1 - 2)).2, t.2.1, (swarmW09C_tripleTau t).2.1],
       by nlinarith [(hcl_01 (3 * s.1 - 2)).1, (hcl_01 (3 * s.1 - 2)).2, t.2.2, (swarmW09C_tripleTau t).2.2]⟩⟩
  let H_fn : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → M := fun p =>
    if p.1.1 ≤ (1 / 3 : ℝ) then K (⟨0, left_mem_Icc.mpr zero_le_one⟩, sTop p.1 p.2)
    else if p.1.1 ≤ (2 / 3 : ℝ) then H_mid_fn (swarmW09C_tripleTau p.1, p.2)
    else K (⟨1, right_mem_Icc.mpr zero_le_one⟩, sBot p.1 p.2)
  have hHmid_0 : ∀ t, H_mid_fn (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
      K (⟨0, left_mem_Icc.mpr zero_le_one⟩, swarmW09C_tripleTau t) := fun t => by
    dsimp only [H_mid_fn]
    split_ifs with h1 h2
    · have ht0 := swarmW09C_tripleTau_eq_zero h1
      have hsL : segL (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
          e₁ (K (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) := by
        dsimp only [segL]; rw [hc₁0, ← add_smul, sub_add_cancel, one_smul]
      rw [ht0, hsL, e₁.left_inv (hK₁ _).1]
    · rfl
    · have ht1 := swarmW09C_tripleTau_eq_one (not_le.mp h2).le
      have hsR : segR (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
          e₂ (K (⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) := by
        dsimp only [segR]; rw [hc₂0, ← add_smul, sub_add_cancel, one_smul]
      rw [ht1, hsR, e₂.left_inv (hK₂ _).1]
  have hHmid_1 : ∀ t, H_mid_fn (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
      K (⟨1, right_mem_Icc.mpr zero_le_one⟩, swarmW09C_tripleTau t) := fun t => by
    dsimp only [H_mid_fn]
    split_ifs with h1 h2
    · have ht0 := swarmW09C_tripleTau_eq_zero h1
      have hsL : segL (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
          e₁ (K (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) := by
        dsimp only [segL]; rw [hc₁1, ← add_smul, sub_add_cancel, one_smul]
      rw [ht0, hsL, e₁.left_inv (hK₁ _).1]
    · rfl
    · have ht1 := swarmW09C_tripleTau_eq_one (not_le.mp h2).le
      have hsR : segR (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
          e₂ (K (⟨1, right_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) := by
        dsimp only [segR]; rw [hc₂1, ← add_smul, sub_add_cancel, one_smul]
      rw [ht1, hsR, e₂.left_inv (hK₂ _).1]
  have hH_cont : Continuous H_fn := by
    have hsTop_c : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => sTop p.1 p.2) :=
      Continuous.subtype_mk
        (((continuous_const.sub (hcl_cont.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).mul
          (continuous_subtype_val.comp continuous_snd)).add
          ((hcl_cont.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
            (continuous_subtype_val.comp (swarmW09C_tripleTau_cont.comp continuous_snd)))) _
    have hsBot_c : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => sBot p.1 p.2) :=
      Continuous.subtype_mk
        (((continuous_const.sub (hcl_cont.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const))).mul
          (continuous_subtype_val.comp (swarmW09C_tripleTau_cont.comp continuous_snd))).add
          ((hcl_cont.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).mul
            (continuous_subtype_val.comp continuous_snd))) _
    refine Continuous.if_le
      (K.continuous.comp (continuous_const.prodMk hsTop_c)) ?_
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · refine Continuous.if_le
        (hHmid_cont.comp ((swarmW09C_tripleTau_cont.comp continuous_fst).prodMk continuous_snd))
        (K.continuous.comp (continuous_const.prodMk hsBot_c))
        (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      intro p hp
      have htau1 := swarmW09C_tripleTau_eq_one (le_of_eq hp.symm)
      have huR0 : uR p.1 = 0 := by dsimp only [uR, clamp01]; rw [hp]; norm_num
      have hsb : sBot p.1 p.2 = swarmW09C_tripleTau p.2 := Subtype.ext (by simp [sBot, huR0])
      rw [htau1, hHmid_1, hsb]
    · intro p hp
      rw [ite_eq_left (by linarith : p.1.1 ≤ (2 / 3 : ℝ))]
      have htau0 := swarmW09C_tripleTau_eq_zero (le_of_eq hp)
      have huL1 : uL p.1 = 1 := by dsimp only [uL, clamp01]; rw [hp]; norm_num
      have hst : sTop p.1 p.2 = swarmW09C_tripleTau p.2 := Subtype.ext (by simp [sTop, huL1])
      rw [htau0, hHmid_0, hst]
  refine ⟨⟨H_fn, hH_cont⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change H_fn (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = _
    dsimp only [H_fn]
    rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hst : sTop ⟨0, left_mem_Icc.mpr zero_le_one⟩ t = t :=
      Subtype.ext (by dsimp only [sTop, uL, clamp01]; norm_num)
    rw [hst]
  · intro t
    change H_fn (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = _
    dsimp only [H_fn]
    rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3),
      ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3)]
    have hsb : sBot ⟨1, right_mem_Icc.mpr zero_le_one⟩ t = t :=
      Subtype.ext (by dsimp only [sBot, uR, clamp01]; norm_num)
    rw [hsb]
  · intro s
    change H_fn (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = _
    dsimp only [H_fn]
    split_ifs with h1 h2
    · have hts := swarmW09C_tripleTau_eq_zero h1
      have hst0 : sTop s ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by
          dsimp only [sTop]
          rw [swarmW09C_tripleTau_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 3)]; simp)
      rw [hts, hst0, hc₁0]
    · dsimp only [H_mid_fn]
      rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      have hsL : segL (swarmW09C_tripleTau s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
          e₁ (c₁ (swarmW09C_tripleTau s)) := by
        dsimp only [segL, uL, clamp01]; norm_num
      rw [hsL, e₁.left_inv (hc₁_in _).1]
    · have hts := swarmW09C_tripleTau_eq_one (not_le.mp h2).le
      have hsb0 : sBot s ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by
          dsimp only [sBot]
          rw [swarmW09C_tripleTau_eq_zero (by norm_num : (0 : ℝ) ≤ 1 / 3)]; simp)
      rw [hts, hsb0, hc₁1]
  · intro s
    change H_fn (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = _
    dsimp only [H_fn]
    split_ifs with h1 h2
    · have hts := swarmW09C_tripleTau_eq_zero h1
      have hst1 : sTop s ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by
          dsimp only [sTop]
          rw [swarmW09C_tripleTau_eq_one (by norm_num : (2 / 3 : ℝ) ≤ 1)]; simp)
      rw [hts, hst1, hc₂0]
    · dsimp only [H_mid_fn]
      rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3),
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3)]
      have hsR : segR (swarmW09C_tripleTau s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
          e₂ (c₂ (swarmW09C_tripleTau s)) := by
        dsimp only [segR, uR, clamp01]; norm_num
      rw [hsR, e₂.left_inv (hc₂_in _).1]
    · have hts := swarmW09C_tripleTau_eq_one (not_le.mp h2).le
      have hsb1 : sBot s ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
        Subtype.ext (by
          dsimp only [sBot]
          rw [swarmW09C_tripleTau_eq_one (by norm_num : (2 / 3 : ℝ) ≤ 1)]; simp)
      rw [hts, hsb1, hc₂1]
  · rintro _ ⟨p, rfl⟩
    change H_fn p ∈ _
    dsimp only [H_fn]
    split_ifs with h1 h2
    · exact Or.inl (Or.inl ⟨_, rfl⟩)
    · dsimp only [H_mid_fn]
      split_ifs with h3 h4
      · exact Or.inl (Or.inr ⟨_, hsegL_mem _, rfl⟩)
      · exact Or.inl (Or.inl ⟨_, rfl⟩)
      · exact Or.inr ⟨_, hsegR_mem _, rfl⟩
    · exact Or.inl (Or.inl ⟨_, rfl⟩)

/-- **Master Core-to-Pushoff Filling-Disc Upgrade**: given a core filling disc `D₀` (boundary
`twoPathLoop α₀ β₀`, disjoint from closed `Obs`, with `HasControlDiameter r η_fill (range D₀)`),
produces `δ > 0` such that for ANY `f, g : C(ClosedD2, M)` with `f x₁ = g y₁`, `f x₂ = g y₂` and
any continuous path homotopies `K_up` (from `α₀` to `f ∘ closedD2Seg x₁ x₂`) and `K_dn` (from `β₀`
to `g ∘ closedD2Seg y₁ y₂`) staying uniformly `< δ` from `α₀` and `β₀` respectively, there exists
a filling disc `D₁` for `whitneySegLoop f g x₁ x₂ y₁ y₂` avoiding `Obs` with
`HasControlDiameter r η_fill (Set.range D₁)`! -/
theorem swarmW09C_exists_fillingDisc_upgrade_margin
    [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr : Continuous r) (η_fill : ControlRadius)
    {Obs : Set M} (hObs_cl : IsClosed Obs)
    (α₀ β₀ : C(Set.Icc (0 : ℝ) 1, M))
    (h0 : α₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = β₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (h1 : α₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = β₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    (D₀ : C(ClosedD2, M))
    (hD₀_bdy : ∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) = swarmW09C_twoPathLoop α₀ β₀ h0 h1 z)
    (hD₀_avoid : Disjoint (Set.range D₀) Obs)
    (hD₀_diam : HasControlDiameter r η_fill (Set.range D₀)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
        (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂)
        (K_up K_dn : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M)),
        (∀ t, K_up (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = α₀ t) →
        (∀ t, K_up (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
          f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2)) →
        (∀ t, K_dn (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = β₀ t) →
        (∀ t, K_dn (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
          g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2)) →
        (∀ s t, dist (K_up (s, t)) (α₀ t) < δ) →
        (∀ s t, dist (K_dn (s, t)) (β₀ t) < δ) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
          Disjoint (Set.range D₁) Obs ∧
          HasControlDiameter r η_fill (Set.range D₁) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hD₀_cpt : IsCompact (Set.range D₀) := isCompact_range D₀.continuous
  obtain ⟨δ_m, hδm_pos, hδm_spec⟩ := swarmW09C_hasControlDiameter_margin hr η_fill hD₀_cpt hD₀_diam
  obtain ⟨δ_o, hδo_pos, hδo_spec⟩ := swarmW09C_compact_disjoint_closed_margin hD₀_cpt hObs_cl hD₀_avoid
  let δ_tot := min δ_m δ_o
  have hδtot_pos : 0 < δ_tot := lt_min hδm_pos hδo_pos
  -- Small Euclidean chart balls at endpoints `p₁ = α₀ 0`, `p₂ = α₀ 1` mapping inside `Metric.ball p_i δ_tot`:
  let p₁ : M := α₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let p₂ : M := α₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hchart_ball : ∀ p : M, ∃ (ρ δ_p : ℝ), 0 < ρ ∧ 0 < δ_p ∧
      Metric.ball (chartAt Euc4 p p) ρ ⊆ (chartAt Euc4 p).target ∧
      (chartAt Euc4 p).symm '' Metric.ball (chartAt Euc4 p p) ρ ⊆ Metric.ball p δ_tot ∧
      ∀ q : M, dist q p < δ_p →
        q ∈ (chartAt Euc4 p).source ∧ chartAt Euc4 p q ∈ Metric.ball (chartAt Euc4 p p) ρ := by
    intro p
    let e := chartAt Euc4 p
    have hp_src : p ∈ e.source := mem_chart_source Euc4 p
    have hp_tgt : e p ∈ e.target := e.map_source hp_src
    have hcont_symm : ContinuousAt e.symm (e p) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hp_tgt)
    have hopen_t : IsOpen (e.target ∩ e.symm ⁻¹' Metric.ball p δ_tot) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target Metric.isOpen_ball
    have hmem_t : e p ∈ e.target ∩ e.symm ⁻¹' Metric.ball p δ_tot :=
      ⟨hp_tgt, show e.symm (e p) ∈ Metric.ball p δ_tot by
        rw [e.left_inv hp_src]; exact Metric.mem_ball_self hδtot_pos⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen_t (e p) hmem_t
    have hopen_s : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e p) ρ) :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hmem_s : p ∈ e.source ∩ e ⁻¹' Metric.ball (e p) ρ :=
      ⟨hp_src, Metric.mem_ball_self hρ_pos⟩
    obtain ⟨δ_p, hδp_pos, hδp_sub⟩ := Metric.isOpen_iff.mp hopen_s p hmem_s
    refine ⟨ρ, δ_p, hρ_pos, hδp_pos, fun z hz => (hρ_sub hz).1, ?_, fun q hq => hδp_sub hq⟩
    rintro _ ⟨z, hz, rfl⟩; exact (hρ_sub hz).2
  obtain ⟨ρ₁, δ₁, _, hδ₁_pos, htgt₁, hsymm₁, hsrc₁⟩ := hchart_ball p₁
  obtain ⟨ρ₂, δ₂, _, hδ₂_pos, htgt₂, hsymm₂, hsrc₂⟩ := hchart_ball p₂
  let δ := min δ_tot (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hδtot_pos (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨δ, hδ_pos, fun f g x₁ x₂ y₁ y₂ hf₁ hf₂ K_up K_dn hKu0 hKu1 hKd0 hKd1 hKu_d hKd_d => ?_⟩
  let e₁ := chartAt Euc4 p₁
  let e₂ := chartAt Euc4 p₂
  let c₁ : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun s => K_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩),
      K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let c₂ : C(Set.Icc (0 : ℝ) 1, M) :=
    ⟨fun s => K_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩),
      K_up.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hKu1_in : ∀ s, K_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∈ e₁.source ∧
      e₁ (K_up (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) ∈ Metric.ball (e₁ p₁) ρ₁ := fun s =>
    hsrc₁ _ (lt_of_lt_of_le (hKu_d s _) ((min_le_right _ _).trans (min_le_left _ _)))
  have hKu2_in : ∀ s, K_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) ∈ e₂.source ∧
      e₂ (K_up (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) ∈ Metric.ball (e₂ p₂) ρ₂ := fun s =>
    hsrc₂ _ (lt_of_lt_of_le (hKu_d s _) ((min_le_right _ _).trans (min_le_right _ _)))
  have hKd1_in : ∀ s, K_dn (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) ∈ e₁.source ∧
      e₁ (K_dn (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩)) ∈ Metric.ball (e₁ p₁) ρ₁ := fun s =>
    hsrc₁ _ (by
      have := hKd_d s ⟨0, left_mem_Icc.mpr zero_le_one⟩
      rw [← h0] at this
      exact lt_of_lt_of_le this ((min_le_right _ _).trans (min_le_left _ _)))
  have hKd2_in : ∀ s, K_dn (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) ∈ e₂.source ∧
      e₂ (K_dn (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩)) ∈ Metric.ball (e₂ p₂) ρ₂ := fun s =>
    hsrc₂ _ (by
      have := hKd_d s ⟨1, right_mem_Icc.mpr zero_le_one⟩
      rw [← h1] at this
      exact lt_of_lt_of_le this ((min_le_right _ _).trans (min_le_right _ _)))
  have hseg0_f : closedD2Seg x₁ x₂ 0 le_rfl zero_le_one = x₁ :=
    Subtype.ext (by simp [closedD2Seg])
  have hseg1_f : closedD2Seg x₁ x₂ 1 zero_le_one le_rfl = x₂ :=
    Subtype.ext (by simp [closedD2Seg])
  have hseg0_g : closedD2Seg y₁ y₂ 0 le_rfl zero_le_one = y₁ :=
    Subtype.ext (by simp [closedD2Seg])
  have hseg1_g : closedD2Seg y₁ y₂ 1 zero_le_one le_rfl = y₂ :=
    Subtype.ext (by simp [closedD2Seg])
  obtain ⟨H_up, hHu0, hHu1, hHuL, hHuR, hHu_rng⟩ :=
    swarmW09C_exists_sideHomotopy_movingEndpoints K_up c₁ c₂ rfl rfl rfl rfl
      e₁ e₂ (e₁ p₁) (e₂ p₂) htgt₁ htgt₂ hKu1_in hKu1_in hKu2_in hKu2_in
  obtain ⟨H_dn, hHd0, hHd1, hHdL, hHdR, hHd_rng⟩ :=
    swarmW09C_exists_sideHomotopy_movingEndpoints K_dn c₁ c₂
      (by change K_up _ = K_dn _; rw [hKu0, hKd0, h0])
      (by change K_up _ = K_dn _; rw [hKu1, hKd1, hseg0_f, hseg0_g]; exact hf₁)
      (by change K_up _ = K_dn _; rw [hKu0, hKd0, h1])
      (by change K_up _ = K_dn _; rw [hKu1, hKd1, hseg1_f, hseg1_g]; exact hf₂)
      e₁ e₂ (e₁ p₁) (e₂ p₂) htgt₁ htgt₂ hKd1_in hKu1_in hKd2_in hKu2_in
  let H := swarmW09C_loopHomotopy_of_upper_lower H_up H_dn
    (fun s => (hHuL s).trans (hHdL s).symm)
    (fun s => (hHuR s).trans (hHdR s).symm)
  let γ₀ := swarmW09C_twoPathLoop α₀ β₀ h0 h1
  let γ₁ := whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂
  obtain ⟨D₁, hD₁_bdy, hD₁_rng⟩ := swarmW09C_paste_annulus_fillingDisc D₀ γ₀ γ₁ hD₀_bdy H
    (fun z => by
      dsimp only [H, swarmW09C_loopHomotopy_of_upper_lower, γ₀, swarmW09C_twoPathLoop, ContinuousMap.coe_mk]
      split_ifs
      · exact (hHu0 _).trans (hKu0 _)
      · exact (hHd0 _).trans (hKd0 _))
    (fun z => by
      dsimp only [H, swarmW09C_loopHomotopy_of_upper_lower, γ₁, whitneySegLoop, ContinuousMap.coe_mk]
      split_ifs
      · exact (hHu1 _).trans (hKu1 _)
      · exact (hHd1 _).trans (hKd1 _))
  -- Show `α₀ t ∈ Set.range D₀` and `β₀ t ∈ Set.range D₀` for all `t : Icc 0 1`!
  have hα₀_in : ∀ t : Set.Icc (0 : ℝ) 1, α₀ t ∈ Set.range D₀ := fun t => by
    let x0 : ℝ := 1 - 2 * t.1
    have hx0_sq : x0 ^ 2 ≤ 1 := by
      have hlo : -1 ≤ x0 := by linarith [t.2.2]
      have hhi : x0 ≤ 1 := by linarith [t.2.1]
      nlinarith
    let y0 : ℝ := Real.sqrt (1 - x0 ^ 2)
    let z : BoundaryS1 := ⟨WithLp.toLp 2 ![x0, y0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![x0, y0] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, y0, Real.sq_sqrt (by linarith : 0 ≤ 1 - x0 ^ 2)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x0, y0] : Euc 2)]⟩
    refine ⟨boundaryS1ToD2 z, ?_⟩
    rw [hD₀_bdy z]
    dsimp only [swarmW09C_twoPathLoop, ContinuousMap.coe_mk]
    have hz1 : (0 : ℝ) ≤ (z : Euc 2) 1 := by simp [z, y0, Real.sqrt_nonneg]
    rw [ite_eq_left hz1]
    congr 1; ext; simp [z, x0]
  have hβ₀_in : ∀ t : Set.Icc (0 : ℝ) 1, β₀ t ∈ Set.range D₀ := fun t => by
    let x0 : ℝ := 1 - 2 * t.1
    have hx0_sq : x0 ^ 2 ≤ 1 := by
      have hlo : -1 ≤ x0 := by linarith [t.2.2]
      have hhi : x0 ≤ 1 := by linarith [t.2.1]
      nlinarith
    let y0 : ℝ := -Real.sqrt (1 - x0 ^ 2)
    let z : BoundaryS1 := ⟨WithLp.toLp 2 ![x0, y0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![x0, y0] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, y0, Real.sq_sqrt (by linarith : 0 ≤ 1 - x0 ^ 2)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x0, y0] : Euc 2)]⟩
    refine ⟨boundaryS1ToD2 z, ?_⟩
    rw [hD₀_bdy z]
    dsimp only [swarmW09C_twoPathLoop, ContinuousMap.coe_mk]
    by_cases hy : (0 : ℝ) ≤ (z : Euc 2) 1
    · rw [ite_eq_left hy]
      have hsq0 : Real.sqrt (1 - x0 ^ 2) = 0 := by
        have : -Real.sqrt (1 - x0 ^ 2) ≥ 0 := hy
        linarith [Real.sqrt_nonneg (1 - x0 ^ 2)]
      have h1x : 1 - x0 ^ 2 = 0 := by
        have := Real.sq_sqrt (by linarith : 0 ≤ 1 - x0 ^ 2); rw [hsq0] at this; linarith
      have hx_pm : x0 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hx_pm with hp | hm
      · have ht0 : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by linarith)
        rw [ht0, ← h0]; congr 1; ext; simp [z, hp]
      · have ht1 : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext (by linarith)
        rw [ht1, ← h1]; congr 1; ext; simp [z, hm]
    · rw [ite_eq_right hy]; congr 1; ext; simp [z, x0]
  have hclose_tot : ∀ x ∈ Set.range D₁, ∃ y ∈ Set.range D₀, dist x y < δ_tot := by
    intro x hx
    rcases hD₁_rng hx with hx0 | ⟨⟨s, z⟩, rfl⟩
    · exact ⟨x, hx0, by simpa using hδtot_pos⟩
    · dsimp only [H, swarmW09C_loopHomotopy_of_upper_lower, ContinuousMap.coe_mk]
      split_ifs
      · rcases hHu_rng ⟨_, rfl⟩ with (⟨⟨s', t'⟩, hEq⟩ | hB1) | hB2
        · exact ⟨α₀ t', hα₀_in t', hEq ▸ lt_of_lt_of_le (hKu_d s' t') (min_le_left _ _)⟩
        · exact ⟨p₁, hα₀_in _, Metric.mem_ball.mp (hsymm₁ hB1)⟩
        · exact ⟨p₂, hα₀_in _, Metric.mem_ball.mp (hsymm₂ hB2)⟩
      · rcases hHd_rng ⟨_, rfl⟩ with (⟨⟨s', t'⟩, hEq⟩ | hB1) | hB2
        · exact ⟨β₀ t', hβ₀_in t', hEq ▸ lt_of_lt_of_le (hKd_d s' t') (min_le_left _ _)⟩
        · exact ⟨p₁, hα₀_in _, Metric.mem_ball.mp (hsymm₁ hB1)⟩
        · exact ⟨p₂, hα₀_in _, Metric.mem_ball.mp (hsymm₂ hB2)⟩
  refine ⟨D₁, hD₁_bdy, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hclose_tot x hx
    exact hδo_spec x ⟨y, hy, lt_of_lt_of_le hxy (min_le_right _ _)⟩
  · exact hδm_spec (Set.range D₁) fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hclose_tot x hx
      exact ⟨y, hy, lt_of_lt_of_le hxy (min_le_left _ _)⟩

end AnnulusPasteAndMargin

/-! ## Section 2: Coordinate-Free `S² \ {u₀}` Stereographic Segments & `G'–G'` Core Fillings -/

section CoordinateFreeStereoAndCoreFills

/-- Coordinate-free stereographic projection from `u₀ : SphereS2` into `u₀⊥ ⊂ Euc 3`:
`y ↦ (1 - ⟨y, u₀⟩)⁻¹ • (y - ⟨y, u₀⟩ • u₀)`. Smooth jointly in `(u₀, y)` on `y ≠ u₀`! -/
def swarmW09C_stereoProj (u₀ y : SphereS2) : Euc 3 :=
  (1 - inner ℝ y.1 u₀.1)⁻¹ • (y.1 - inner ℝ y.1 u₀.1 • u₀.1)

/-- Coordinate-free inverse stereographic projection from `u₀⊥ ⊂ Euc 3` into `SphereS2 \ {u₀}`:
`p ↦ (1 + ‖p‖²)⁻¹ • (2 • p + (‖p‖² - 1) • u₀)`. Smooth jointly in `(u₀, p)` everywhere! -/
def swarmW09C_stereoInvVec (u₀ : SphereS2) (p : Euc 3) : Euc 3 :=
  (1 + ‖p‖ ^ 2)⁻¹ • ((2 : ℝ) • p + (‖p‖ ^ 2 - 1) • u₀.1)

lemma swarmW09C_inner_lt_one_of_ne {u₀ y : SphereS2} (hne : y ≠ u₀) :
    inner ℝ y.1 u₀.1 < 1 := by
  have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hu1 : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  have hpos : 0 < ‖y.1 - u₀.1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))))
  have hexp : ‖y.1 - u₀.1‖ ^ 2 = ‖y.1‖ ^ 2 - 2 * inner ℝ y.1 u₀.1 + ‖u₀.1‖ ^ 2 :=
    norm_sub_sq_real y.1 u₀.1
  rw [hy1, hu1] at hexp; linarith

lemma swarmW09C_stereoProj_orth (u₀ y : SphereS2) :
    inner ℝ (swarmW09C_stereoProj u₀ y) u₀.1 = 0 := by
  have hu1 : ‖u₀.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u₀.2]; norm_num
  unfold swarmW09C_stereoProj
  rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu1]
  simp

lemma swarmW09C_stereoInvVec_mem_sphere {u₀ : SphereS2} {p : Euc 3}
    (horth : inner ℝ p u₀.1 = 0) :
    swarmW09C_stereoInvVec u₀ p ∈ SphereS2 := by
  have hu1 : ‖u₀.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u₀.2]; norm_num
  have hd_pos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖swarmW09C_stereoInvVec u₀ p‖ ^ 2 = 1 := by
    unfold swarmW09C_stereoInvVec
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_pow,
      norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, horth]
    simp only [Real.norm_eq_abs, mul_zero, add_zero, conj_trivial]
    rw [mul_pow, mul_pow, sq_abs, sq_abs, hu1]
    field_simp [hd_pos.ne']; ring
  nlinarith [norm_nonneg (swarmW09C_stereoInvVec u₀ p)]

lemma swarmW09C_stereoInvVec_ne_pole {u₀ : SphereS2} {p : Euc 3}
    (horth : inner ℝ p u₀.1 = 0) :
    swarmW09C_stereoInvVec u₀ p ≠ u₀.1 := by
  intro hEq
  have hu1 : ‖u₀.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u₀.2]; norm_num
  have hd_pos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have h1 := congrArg (fun v : Euc 3 => inner ℝ v u₀.1) hEq
  dsimp only [swarmW09C_stereoInvVec] at h1
  rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
    horth, real_inner_self_eq_norm_sq, hu1] at h1
  simp only [conj_trivial, mul_zero, zero_add, mul_one] at h1
  have : ‖p‖ ^ 2 - 1 = 1 + ‖p‖ ^ 2 := by
    have := (inv_mul_eq_one₀ hd_pos.ne').mp h1; linarith
  linarith

lemma swarmW09C_stereoInvVec_proj {u₀ y : SphereS2} (hne : y ≠ u₀) :
    swarmW09C_stereoInvVec u₀ (swarmW09C_stereoProj u₀ y) = y.1 := by
  set c : ℝ := inner ℝ y.1 u₀.1
  have hc_lt : c < 1 := swarmW09C_inner_lt_one_of_ne hne
  have h1c : 1 - c ≠ 0 := by linarith
  have h1c_pos : 0 < 1 - c := by linarith
  have hy1 : ‖y.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.2]; norm_num
  have hu1 : ‖u₀.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u₀.2]; norm_num
  have hp_sq : ‖swarmW09C_stereoProj u₀ y‖ ^ 2 = (1 + c) / (1 - c) := by
    unfold swarmW09C_stereoProj
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr h1c_pos.le), inv_pow,
      norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hy1, hu1]
    change ((1 - c) ^ 2)⁻¹ * (1 - 2 * (c * c) + c ^ 2 * 1) = (1 + c) / (1 - c)
    field_simp [h1c]; ring
  unfold swarmW09C_stereoInvVec
  rw [hp_sq]
  have hd : 1 + (1 + c) / (1 - c) = 2 / (1 - c) := by field_simp [h1c]; ring
  have hn : (1 + c) / (1 - c) - 1 = 2 * c / (1 - c) := by field_simp [h1c]; ring
  rw [hd, hn]
  unfold swarmW09C_stereoProj
  change (2 / (1 - c))⁻¹ • ((2 : ℝ) • ((1 - c)⁻¹ • (y.1 - c • u₀.1)) + (2 * c / (1 - c)) • u₀.1) = y.1
  rw [smul_smul, smul_sub, smul_smul, sub_add_eq_add_sub, add_comm, ← sub_add_eq_add_sub]
  have hcoef_u : 2 * c / (1 - c) - 2 * (1 - c)⁻¹ * c = 0 := by field_simp [h1c]; ring
  rw [← sub_smul, hcoef_u, zero_smul, zero_add, smul_smul]
  have hcoef_y : (2 / (1 - c))⁻¹ * (2 * (1 - c)⁻¹) = 1 := by field_simp [h1c]
  rw [hcoef_y, one_smul]

lemma swarmW09C_stereoProj_invVec {u₀ : SphereS2} {p : Euc 3}
    (horth : inner ℝ p u₀.1 = 0) :
    swarmW09C_stereoProj u₀ ⟨swarmW09C_stereoInvVec u₀ p, swarmW09C_stereoInvVec_mem_sphere horth⟩ = p := by
  have hu1 : ‖u₀.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u₀.2]; norm_num
  have hd_pos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hc : inner ℝ (swarmW09C_stereoInvVec u₀ p) u₀.1 = (‖p‖ ^ 2 - 1) / (1 + ‖p‖ ^ 2) := by
    unfold swarmW09C_stereoInvVec
    rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
      horth, real_inner_self_eq_norm_sq, hu1]
    simp only [conj_trivial, mul_zero, zero_add, mul_one]; ring
  unfold swarmW09C_stereoProj
  change (1 - inner ℝ (swarmW09C_stereoInvVec u₀ p) u₀.1)⁻¹ •
    (swarmW09C_stereoInvVec u₀ p - inner ℝ (swarmW09C_stereoInvVec u₀ p) u₀.1 • u₀.1) = p
  rw [hc]
  have h1c : 1 - (‖p‖ ^ 2 - 1) / (1 + ‖p‖ ^ 2) = 2 / (1 + ‖p‖ ^ 2) := by
    field_simp [hd_pos.ne']; ring
  rw [h1c]
  unfold swarmW09C_stereoInvVec
  rw [smul_add, smul_smul, smul_smul, add_sub_assoc, ← sub_smul]
  have hcu : (1 + ‖p‖ ^ 2)⁻¹ * (‖p‖ ^ 2 - 1) - (‖p‖ ^ 2 - 1) / (1 + ‖p‖ ^ 2) = 0 := by
    field_simp [hd_pos.ne']; ring
  rw [hcu, zero_smul, add_zero, smul_smul]
  have hcp : (2 / (1 + ‖p‖ ^ 2))⁻¹ * ((1 + ‖p‖ ^ 2)⁻¹ * 2) = 1 := by
    field_simp [hd_pos.ne']
  rw [hcp, one_smul]

/-- Coordinate-free stereographic segment joining `a, b ∈ SphereS2 \ {u₀}` inside `SphereS2 \ {u₀}`. -/
def swarmW09C_stereoSeg (u₀ a b : SphereS2) (t : ℝ) : SphereS2 :=
  let p := (1 - t) • swarmW09C_stereoProj u₀ a + t • swarmW09C_stereoProj u₀ b
  ⟨swarmW09C_stereoInvVec u₀ p, swarmW09C_stereoInvVec_mem_sphere (by
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      swarmW09C_stereoProj_orth, swarmW09C_stereoProj_orth]; simp)⟩

lemma swarmW09C_stereoSeg_ne_pole (u₀ a b : SphereS2) (t : ℝ) :
    swarmW09C_stereoSeg u₀ a b t ≠ u₀ := fun h =>
  swarmW09C_stereoInvVec_ne_pole (by
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      swarmW09C_stereoProj_orth, swarmW09C_stereoProj_orth]; simp)
    (congrArg Subtype.val h)

lemma swarmW09C_stereoSeg_zero {u₀ a b : SphereS2} (ha : a ≠ u₀) :
    swarmW09C_stereoSeg u₀ a b 0 = a := Subtype.ext (by
  simp only [swarmW09C_stereoSeg, sub_zero, one_smul, zero_smul, add_zero]
  exact swarmW09C_stereoInvVec_proj ha)

lemma swarmW09C_stereoSeg_one {u₀ a b : SphereS2} (hb : b ≠ u₀) :
    swarmW09C_stereoSeg u₀ a b 1 = b := Subtype.ext (by
  simp only [swarmW09C_stereoSeg, sub_self, zero_smul, one_smul, zero_add]
  exact swarmW09C_stereoInvVec_proj hb)

/-- Joint continuity of `swarmW09C_stereoProj` at every `(u₀, y)` with `y ≠ u₀`. -/
lemma swarmW09C_stereoProj_continuousAt {u₀ y : SphereS2} (hne : y ≠ u₀) :
    ContinuousAt (fun q : SphereS2 × SphereS2 => swarmW09C_stereoProj q.1 q.2) (u₀, y) := by
  have h1c : 1 - inner ℝ y.1 u₀.1 ≠ 0 := by linarith [swarmW09C_inner_lt_one_of_ne hne]
  have hc : Continuous (fun q : SphereS2 × SphereS2 => inner ℝ q.2.1 q.1.1) :=
    (continuous_subtype_val.comp continuous_snd).inner (continuous_subtype_val.comp continuous_fst)
  exact ((continuousAt_const.sub hc.continuousAt).inv₀ h1c).smul
    ((continuous_subtype_val.comp continuous_snd).continuousAt.sub
      (hc.continuousAt.smul (continuous_subtype_val.comp continuous_fst).continuousAt))

lemma swarmW09C_stereoInvVec_continuous :
    Continuous (fun q : SphereS2 × Euc 3 => swarmW09C_stereoInvVec q.1 q.2) := by
  have hn2 : Continuous (fun q : SphereS2 × Euc 3 => ‖q.2‖ ^ 2) := continuous_snd.norm.pow 2
  have hden : Continuous (fun q : SphereS2 × Euc 3 => (1 : ℝ) + ‖q.2‖ ^ 2) := continuous_const.add hn2
  exact Continuous.smul
    (hden.inv₀ fun q => ne_of_gt (by linarith [sq_nonneg ‖q.2‖]))
    ((Continuous.smul (continuous_const (y := (2 : ℝ))) continuous_snd).add
      (Continuous.smul (hn2.sub (continuous_const (y := (1 : ℝ)))) (continuous_subtype_val.comp continuous_fst)))

lemma swarmW09C_stereoProj_continuousOn :
    ContinuousOn (fun q : SphereS2 × SphereS2 => swarmW09C_stereoProj q.1 q.2)
      {q : SphereS2 × SphereS2 | q.2 ≠ q.1} := fun _ hq =>
  (swarmW09C_stereoProj_continuousAt hq).continuousWithinAt

/-- General parametric continuity of `swarmW09C_stereoSeg` on any topological space `X`
(handles `u₀ = northPoleS2` seamlessly with zero coordinate singularity!). -/
lemma swarmW09C_stereoSeg_continuous_comp {X : Type*} [TopologicalSpace X]
    {u₀ a b : X → SphereS2} {t : X → ℝ}
    (hu : Continuous u₀) (ha : Continuous a) (hb : Continuous b) (ht : Continuous t)
    (ha_ne : ∀ x, a x ≠ u₀ x) (hb_ne : ∀ x, b x ≠ u₀ x) :
    Continuous (fun x => swarmW09C_stereoSeg (u₀ x) (a x) (b x) (t x)) := by
  have hpa : Continuous (fun x => swarmW09C_stereoProj (u₀ x) (a x)) := by
    have h1 : Continuous (fun x => inner ℝ (a x).1 (u₀ x).1) :=
      (continuous_subtype_val.comp ha).inner (continuous_subtype_val.comp hu)
    have hden : Continuous (fun x => (1 : ℝ) - inner ℝ (a x).1 (u₀ x).1) :=
      continuous_const.sub h1
    exact (hden.inv₀ fun x => ne_of_gt (sub_pos.mpr (swarmW09C_inner_lt_one_of_ne (ha_ne x)))).smul
      ((continuous_subtype_val.comp ha).sub (h1.smul (continuous_subtype_val.comp hu)))
  have hpb : Continuous (fun x => swarmW09C_stereoProj (u₀ x) (b x)) := by
    have h1 : Continuous (fun x => inner ℝ (b x).1 (u₀ x).1) :=
      (continuous_subtype_val.comp hb).inner (continuous_subtype_val.comp hu)
    have hden : Continuous (fun x => (1 : ℝ) - inner ℝ (b x).1 (u₀ x).1) :=
      continuous_const.sub h1
    exact (hden.inv₀ fun x => ne_of_gt (sub_pos.mpr (swarmW09C_inner_lt_one_of_ne (hb_ne x)))).smul
      ((continuous_subtype_val.comp hb).sub (h1.smul (continuous_subtype_val.comp hu)))
  have hp : Continuous (fun x =>
      (1 - t x) • swarmW09C_stereoProj (u₀ x) (a x) +
        t x • swarmW09C_stereoProj (u₀ x) (b x)) :=
    ((continuous_const.sub ht).smul hpa).add (ht.smul hpb)
  exact Continuous.subtype_mk
    (swarmW09C_stereoInvVec_continuous.comp (hu.prodMk hp)) _

/-- Continuous path `C(Icc 0 1, SphereS2)` for `swarmW09C_stereoSeg u₀ a b`. -/
def swarmW09C_stereoSegPath (u₀ a b : SphereS2) (ha : a ≠ u₀) (hb : b ≠ u₀) :
    C(Set.Icc (0 : ℝ) 1, SphereS2) :=
  ⟨fun t => swarmW09C_stereoSeg u₀ a b t.1,
    swarmW09C_stereoSeg_continuous_comp continuous_const continuous_const continuous_const
      continuous_subtype_val (fun _ => ha) (fun _ => hb)⟩

private lemma swarmW09C_sphereReflectTo_add (u₀ : SphereS2) (v w : Euc 3) :
    sphereReflectTo u₀ (v + w) = sphereReflectTo u₀ v + sphereReflectTo u₀ w := by
  unfold sphereReflectTo
  split_ifs
  · rfl
  · dsimp only
    rw [inner_add_left, mul_add, add_div, add_smul]; abel

private lemma swarmW09C_sphereReflectTo_smul (u₀ : SphereS2) (c : ℝ) (v : Euc 3) :
    sphereReflectTo u₀ (c • v) = c • sphereReflectTo u₀ v := by
  unfold sphereReflectTo
  split_ifs
  · rfl
  · dsimp only
    rw [inner_smul_left]; simp only [conj_trivial]
    rw [smul_sub c v, smul_smul]; congr 2; ring

private lemma swarmW09C_sphereReflectTo_hemiMinus_eq (u₀ : SphereS2) (w : Euc 2) :
    sphereReflectTo u₀ (sphereS2HemisphereMinus w) =
      swarmW09C_stereoInvVec u₀ (sphereReflectTo u₀ (WithLp.toLp 2 ![w 0, w 1, 0])) := by
  let w3 : Euc 3 := WithLp.toLp 2 ![w 0, w 1, 0]
  have hw_sq : ‖w3‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [w3, Real.norm_eq_abs, sq_abs]
  have hRw_sq : ‖sphereReflectTo u₀ w3‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [sphereReflectTo_norm_sq, hw_sq]
  have hhm : sphereS2HemisphereMinus w =
      (1 + (w 0 ^ 2 + w 1 ^ 2))⁻¹ • ((2 : ℝ) • w3 + (w 0 ^ 2 + w 1 ^ 2 - 1) • northPoleS2.1) := by
    ext i; fin_cases i <;> simp [sphereS2HemisphereMinus, stereoDenom, w3, northPoleS2] <;> ring
  rw [hhm, swarmW09C_sphereReflectTo_smul, swarmW09C_sphereReflectTo_add,
    swarmW09C_sphereReflectTo_smul, swarmW09C_sphereReflectTo_smul, sphereReflectTo_northPole]
  unfold swarmW09C_stereoInvVec
  rw [hRw_sq]

/-- **Exact Match with `SwarmW09CentralPipeStep.eq_inner`**:
straight Euclidean line segments in `Euc 2` under `sphereReflectTo u₀ ∘ sphereS2HemisphereMinus`
equal the coordinate-free stereographic segment `swarmW09C_stereoSeg u₀` **pointwise verbatim**! -/
theorem swarmW09C_sphereReflectTo_hemiMinus_seg_eq (u₀ : SphereS2) (w₁ w₂ : Euc 2) (t : ℝ) :
    (⟨sphereReflectTo u₀ (sphereS2HemisphereMinus ((1 - t) • w₁ + t • w₂)),
      sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ : SphereS2) =
    swarmW09C_stereoSeg u₀
      ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus w₁),
        sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
      ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus w₂),
        sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ t := by
  let w3 : Euc 2 → Euc 3 := fun w => WithLp.toLp 2 ![w 0, w 1, 0]
  have horth : ∀ w : Euc 2, inner ℝ (sphereReflectTo u₀ (w3 w)) u₀.1 = 0 := fun w => by
    rw [← sphereReflectTo_northPole u₀, sphereReflectTo_inner,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [w3, northPoleS2]
  have hproj : ∀ w : Euc 2,
      swarmW09C_stereoProj u₀
        ⟨sphereReflectTo u₀ (sphereS2HemisphereMinus w),
          sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ =
        sphereReflectTo u₀ (w3 w) := fun w => by
    have heq : (⟨sphereReflectTo u₀ (sphereS2HemisphereMinus w),
        sphereReflectTo_mem_sphere u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ : SphereS2) =
        ⟨swarmW09C_stereoInvVec u₀ (sphereReflectTo u₀ (w3 w)),
          swarmW09C_stereoInvVec_mem_sphere (horth w)⟩ :=
      Subtype.ext (swarmW09C_sphereReflectTo_hemiMinus_eq u₀ w)
    rw [heq]
    exact swarmW09C_stereoProj_invVec (horth w)
  apply Subtype.ext
  change sphereReflectTo u₀ (sphereS2HemisphereMinus ((1 - t) • w₁ + t • w₂)) =
    swarmW09C_stereoInvVec u₀ ((1 - t) • _ + t • _)
  rw [swarmW09C_sphereReflectTo_hemiMinus_eq, hproj w₁, hproj w₂]
  congr 1
  have hlin : w3 ((1 - t) • w₁ + t • w₂) = (1 - t) • w3 w₁ + t • w3 w₂ := by
    ext i; fin_cases i <;> simp [w3]
  change sphereReflectTo u₀ (w3 ((1 - t) • w₁ + t • w₂)) = _
  rw [hlin, swarmW09C_sphereReflectTo_add, swarmW09C_sphereReflectTo_smul,
    swarmW09C_sphereReflectTo_smul]

/-- **Pre-Clifford Locally Finite Stereographic `G'–G'` Core Filling Discs**:
Given `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)`, `excision`, balanced `G'–G'`
intersections (`hG_ne_bal`, `hG_self_bal`), outer-collar disjointness of `S.G'` cores, and loop
radius `p1aRebasedOuterRadius η_fill` on intersecting `G' i ∪ G' j` pairs:
builds fixed-point-free opposite-sign involutions `inv_ne i j` and `inv_self i` AND a **single
locally finite family** of `η_fill`-controlled filling discs in `M \ S.obstacleWExt` whose
boundaries are the exact coordinate-free stereographic core loops `swarmW09C_twoPathLoop`! -/
theorem swarmW09C_exists_G'_core_fillingDiscs
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (excision : P1ARelativeCollarExcision
      (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P S.F'))
    (hG_ne_bal : ∀ i j : ι, i ≠ j →
      IsAlgebraicallyBalanced {p : SphereS2 × SphereS2 | (S.G' i).core p.1 = (S.G' j).core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (S.G' i) p.1) (sphereLocalCoreMap4D (S.G' j) p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)))
    (hG_self_bal : ∀ i : ι,
      IsAlgebraicallyBalanced
        {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (S.G' i).core p.1 = (S.G' i).core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (S.G' i) p.1) (sphereLocalCoreMap4D (S.G' i) p.2)
          (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)))
    (hG_col : ∀ (i : ι) (m : S.κ),
      Disjoint (Set.range (S.G' i).core)
        ((S.outerCollar m).collarMap '' outerCollarClosedHalf))
    (hG_loop_small : ∀ i j : ι, (Set.range (S.G' i).core ∩ Set.range (S.G' j).core).Nonempty →
      HasControlDiameter r (p1aRebasedOuterRadius η_fill)
        (Set.range (S.G' i).core ∪ Set.range (S.G' j).core)) :
    let u₀ : ι → SphereS2 := fun i => (S.geom_dual_diag i).choose_spec.choose
    let PairDom : ι → ι → Type := fun i j =>
      {p : SphereS2 × SphereS2 // (i ≠ j ∨ p.1 ≠ p.2) ∧ (S.G' i).core p.1 = (S.G' j).core p.2}
    ∃ (inv : ∀ i j : ι, PairDom i j → PairDom i j)
      (D : (Σ i j : ι, PairDom i j) → C(ClosedD2, M)),
      (∀ i j, Function.Involutive (inv i j)) ∧
      (∀ i j (p : PairDom i j), inv i j p ≠ p) ∧
      (∀ i j (p : PairDom i j),
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (S.G' i) (inv i j p).1.1)
          (sphereLocalCoreMap4D (S.G' j) (inv i j p).1.2)
          (sphereLocalCoord4D (inv i j p).1.1) (sphereLocalCoord4D (inv i j p).1.2) =
        -(manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (S.G' i) p.1.1)
          (sphereLocalCoreMap4D (S.G' j) p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
      (∀ (i j : ι) (p : PairDom i j)
        (hp1 : p.1.1 ≠ u₀ i) (hp2 : (inv i j p).1.1 ≠ u₀ i)
        (hq1 : p.1.2 ≠ u₀ j) (hq2 : (inv i j p).1.2 ≠ u₀ j)
        (z : BoundaryS1),
        D ⟨i, j, p⟩ (boundaryS1ToD2 z) =
          swarmW09C_twoPathLoop
            ((S.G' i).core.comp (swarmW09C_stereoSegPath (u₀ i) p.1.1 (inv i j p).1.1 hp1 hp2))
            ((S.G' j).core.comp (swarmW09C_stereoSegPath (u₀ j) p.1.2 (inv i j p).1.2 hq1 hq2))
            (by simp [swarmW09C_stereoSegPath, swarmW09C_stereoSeg_zero hp1,
                  swarmW09C_stereoSeg_zero hq1, p.2.2])
            (by simp [swarmW09C_stereoSegPath, swarmW09C_stereoSeg_one hp2,
                  swarmW09C_stereoSeg_one hq2, (inv i j p).2.2]) z) ∧
      (∀ idx, Disjoint (Set.range (D idx)) S.obstacleWExt) ∧
      (∀ idx, HasControlDiameter r η_fill (Set.range (D idx))) ∧
      LocallyFinite (fun idx => Set.range (D idx)) := by
  classical
  let u₀ : ι → SphereS2 := fun i => (S.geom_dual_diag i).choose_spec.choose
  have hu₀_hit : ∀ i, (S.F' i).core (S.geom_dual_diag i).choose = (S.G' i).core (u₀ i) := fun i =>
    (S.geom_dual_diag i).choose_spec.choose_spec
  let PairSet : ι → ι → Set (SphereS2 × SphereS2) := fun i j =>
    {p : SphereS2 × SphereS2 | (i ≠ j ∨ p.1 ≠ p.2) ∧ (S.G' i).core p.1 = (S.G' j).core p.2}
  let sgnFn : ∀ i j : ι, SphereS2 × SphereS2 → ℤ := fun i j p =>
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (S.G' i) p.1) (sphereLocalCoreMap4D (S.G' j) p.2)
      (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)
  have hbal : ∀ i j : ι, IsAlgebraicallyBalanced (PairSet i j) (sgnFn i j) := fun i j => by
    by_cases hij : i = j
    · subst hij
      have hEq : PairSet i i = {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (S.G' i).core p.1 = (S.G' i).core p.2} := by
        ext p; simp [PairSet]
      rw [hEq]; exact hG_self_bal i
    · have hEq : PairSet i j = {p : SphereS2 × SphereS2 | (S.G' i).core p.1 = (S.G' j).core p.2} := by
        ext p; simp [PairSet, hij]
      rw [hEq]; exact hG_ne_bal i j hij
  have hInvEx : ∀ i j : ι, ∃ inv : PairSet i j → PairSet i j,
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧ (∀ p, sgnFn i j (inv p).1 = -(sgnFn i j p.1)) :=
    fun i j => by
      obtain ⟨inv, h1, h2, h3, _⟩ := swarmW09C_involution_of_isAlgebraicallyBalanced (hbal i j)
      exact ⟨inv, h1, h2, h3⟩
  choose inv hinv_invol hinv_nofix hinv_sgn using hInvEx
  -- No `G'–G'` intersection touches `u₀ i` or `u₀ j` (by `S.no_triple`!).
  have hne_pole1 : ∀ (i j : ι) (p : PairSet i j), p.1.1 ≠ u₀ i := fun i j p h => by
    have hF : (S.F' i).core (S.geom_dual_diag i).choose = (S.G' i).core p.1.1 := by
      rw [h]; exact hu₀_hit i
    have hne_ab : (Sum.inr (i, p.1.1) : SheetDom ι) ≠ Sum.inr (j, p.1.2) := fun heq => by
      have hp := Sum.inr_injective heq
      rcases p.2.1 with hij | hp12
      · exact hij (congrArg Prod.fst hp)
      · exact hp12 (congrArg Prod.snd hp)
    exact S.no_triple (Sum.inr (i, p.1.1)) (Sum.inr (j, p.1.2))
      (Sum.inl (i, (S.geom_dual_diag i).choose))
      hne_ab (by intro h; cases h) (by intro h; cases h) p.2.2 hF.symm
  have hne_pole2 : ∀ (i j : ι) (p : PairSet i j), p.1.2 ≠ u₀ j := fun i j p h => by
    have hF : (S.F' j).core (S.geom_dual_diag j).choose = (S.G' j).core p.1.2 := by
      rw [h]; exact hu₀_hit j
    have hne_ab : (Sum.inr (j, p.1.2) : SheetDom ι) ≠ Sum.inr (i, p.1.1) := fun heq => by
      have hp := Sum.inr_injective heq
      rcases p.2.1 with hij | hp12
      · exact hij (congrArg Prod.fst hp).symm
      · exact hp12 (congrArg Prod.snd hp).symm
    exact S.no_triple (Sum.inr (j, p.1.2)) (Sum.inr (i, p.1.1))
      (Sum.inl (j, (S.geom_dual_diag j).choose))
      hne_ab (by intro h; cases h) (by intro h; cases h) p.2.2.symm hF.symm
  let J := Σ i j : ι, PairSet i j
  let anchor : J → ι := fun idx => idx.1
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hfin_fiber : ∀ i : ι, (anchor ⁻¹' {i}).Finite := by
    intro i
    have hG_lf : LocallyFinite (fun j : ι => Set.range (S.G' j).core) :=
      S.FG'_lf.subset fun j => ((S.G' j).range_core_subset).trans Set.subset_union_right
    have hHit_j_fin : {j : ι | (Set.range (S.G' j).core ∩ Set.range (S.G' i).core).Nonempty}.Finite :=
      hG_lf.finite_nonempty_inter_compact (isCompact_range (S.G' i).core.continuous)
    let S_fib : Set J := ⋃ j ∈ {j : ι | (Set.range (S.G' j).core ∩ Set.range (S.G' i).core).Nonempty},
      (fun p : PairSet i j => (⟨i, j, p⟩ : J)) '' Set.univ
    have hS_fin : S_fib.Finite := hHit_j_fin.biUnion fun j _ => by
      have : Finite (PairSet i j) := (hbal i j).1.to_subtype
      exact Set.finite_univ.image _
    refine hS_fin.subset ?_
    rintro ⟨i', j, p⟩ hi'
    have hi_eq : i' = i := hi'
    cases hi_eq
    exact Set.mem_iUnion₂.mpr ⟨j, ⟨(S.G' _).core p.1.1, ⟨p.1.2, p.2.2.symm⟩, ⟨p.1.1, rfl⟩⟩, p, trivial, rfl⟩
  let γ : J → C(BoundaryS1, M) := fun ⟨i, j, p⟩ =>
    swarmW09C_twoPathLoop
      ((S.G' i).core.comp (swarmW09C_stereoSegPath (u₀ i) p.1.1 (inv i j p).1.1
        (hne_pole1 i j p) (hne_pole1 i j (inv i j p))))
      ((S.G' j).core.comp (swarmW09C_stereoSegPath (u₀ j) p.1.2 (inv i j p).1.2
        (hne_pole2 i j p) (hne_pole2 i j (inv i j p))))
      (by simp [swarmW09C_stereoSegPath, swarmW09C_stereoSeg_zero (hne_pole1 i j p),
            swarmW09C_stereoSeg_zero (hne_pole2 i j p), p.2.2])
      (by simp [swarmW09C_stereoSegPath, swarmW09C_stereoSeg_one (hne_pole1 i j (inv i j p)),
            swarmW09C_stereoSeg_one (hne_pole2 i j (inv i j p)), (inv i j p).2.2])
  have hG_punct_avoid : ∀ (i : ι) (u : SphereS2), u ≠ u₀ i → (S.G' i).core u ∉ S.obstacleWExt := by
    intro i u hu hmem
    rcases hmem with ((hK | hBdy) | hF) | hCol
    · exact Set.disjoint_left.mp (S.G' i).disjoint_K ((S.G' i).range_core_subset ⟨u, rfl⟩) hK
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hBdy
      exact Set.disjoint_left.mp (S.G'_disj_bdy i l) ((S.G' i).range_core_subset ⟨u, rfl⟩) hl
    · obtain ⟨l, x, hx⟩ := Set.mem_iUnion.mp hF
      by_cases hli : l = i
      · cases hli
        exact hu ((S.geom_dual_diag_unique _ x _ u (u₀ _) hx (hu₀_hit _)).2)
      · exact Set.disjoint_left.mp (S.geom_dual_off_diag l i hli) ⟨x, hx⟩ ⟨u, rfl⟩
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hG_col i m) ⟨u, rfl⟩ hm
  have hγ_sub : ∀ idx : J, Set.range (γ idx) ⊆ Set.range (S.G' idx.1).core ∪ Set.range (S.G' idx.2.1).core := by
    rintro ⟨i, j, p⟩
    refine (swarmW09C_twoPathLoop_range_subset _ _ _ _).trans (Set.union_subset_union ?_ ?_)
    · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  have hγ_avoid : ∀ idx : J, Disjoint (Set.range (γ idx)) S.obstacleWExt := by
    rintro ⟨i, j, p⟩
    rw [Set.disjoint_left]
    intro y hy
    rcases swarmW09C_twoPathLoop_range_subset _ _ _ _ hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact hG_punct_avoid i _ (swarmW09C_stereoSeg_ne_pole _ _ _ _)
    · exact hG_punct_avoid j _ (swarmW09C_stereoSeg_ne_pole _ _ _ _)
  have hγ_small : ∀ idx : J, HasControlDiameter r (p1aRebasedOuterRadius η_fill) (Set.range (γ idx)) := by
    rintro ⟨i, j, p⟩
    exact (hG_loop_small i j ⟨(S.G' i).core p.1.1, ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.2.symm⟩⟩).mono
      (hγ_sub ⟨i, j, p⟩)
  have hγ_meet : ∀ idx : J, (Set.range (γ idx) ∩ Set.range (S.G' (anchor idx)).framing).Nonempty := by
    rintro ⟨i, j, p⟩
    let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
    refine ⟨γ ⟨i, j, p⟩ z0, ⟨z0, rfl⟩, ?_⟩
    have hval : γ ⟨i, j, p⟩ z0 = (S.G' i).core p.1.1 := by
      dsimp only [γ, swarmW09C_twoPathLoop, ContinuousMap.coe_mk]
      rw [ite_eq_left (by simp [z0] : (0 : ℝ) ≤ (z0 : Euc 2) 1)]
      change (S.G' i).core (swarmW09C_stereoSeg (u₀ i) p.1.1 (inv i j p).1.1 ((1 - (z0 : Euc 2) 0) / 2)) = _
      have : (1 - (z0 : Euc 2) 0) / 2 = 0 := by simp [z0]
      rw [this, swarmW09C_stereoSeg_zero (hne_pole1 i j p)]
    rw [hval]
    exact (S.G' i).range_core_subset ⟨p.1.1, rfl⟩
  obtain ⟨D, hDbdy, hDavoid, hDsmall, hDlf⟩ :=
    swarmW09_exists_G'_fillingDiscs_lf S excision anchor hfin_fiber γ hγ_small hγ_avoid hγ_meet
  refine ⟨inv, D, hinv_invol, hinv_nofix, hinv_sgn, ?_, hDavoid, hDsmall, hDlf⟩
  intro i j p hp1 hp2 hq1 hq2 z
  exact hDbdy ⟨i, j, p⟩ z

end CoordinateFreeStereoAndCoreFills

#print axioms swarmW09C_hasControlDiameter_margin
#print axioms swarmW09C_compact_disjoint_closed_margin
#print axioms swarmW09C_paste_annulus_fillingDisc
#print axioms swarmW09C_exists_sideHomotopy_movingEndpoints
#print axioms swarmW09C_exists_fillingDisc_upgrade_margin
#print axioms swarmW09C_stereoSeg_continuous_comp
#print axioms swarmW09C_sphereReflectTo_hemiMinus_seg_eq
#print axioms swarmW09C_exists_G'_core_fillingDiscs

end Poincare4DModern.Core
