import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Pushoffs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B2_ContractionAndHomotopy4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Seal (Part 03B1) — 2-Parameter Constant-Offset Disc Stability, Sym-Cap Orientation Signs, & Pushoff Ribbon Homotopies

Provides the self-contained analytic and homotopic engines used by M3's piping closer (`03B`):

1. **Section 1 — Uniform Local Injectivity, Small Convex Chart Balls, & 2-Parameter Constant-Offset Disc Stability**:
   - `swarmV5Seal_disc_framing_diag_inj`: near-diagonal injectivity of `D.framing`.
   - `swarmV5Seal_exists_small_convex_chartBall`: convex chart ball around `m₀ ∉ Obs` avoiding
     closed `Obs` with `HasControlDiameter r η_loc`.
   - `swarmV5Seal_twoDisc_constOffset_stability_ne` & `_self`: uniform 2-parameter constant-offset
     stability (`D₁(·, w₁)` vs `D₂(·, w₂)` and `D(·, w₁)` vs `D(·, w₂)` for `w₁ ≠ w₂`) with exact
     transverse sign preservation and local convex chart-ball homotopy `H_fib`.
   - `swarmV5Seal_symSphere_model_injOn`: global injectivity of `S.sphere.framing` on the model zone
     `{1/128 < symRadSqB ∧ 1/128 < symRadSqA} × closedBall 0 δ_emb`.
2. **Section 2 — Pushoff Sheet Offsets, Exact Opposite Orientation Signs, & Generalized Pushoff Ribbon Homotopies**:
   - `swarmV5SealSymPushSheetB` & `swarmV5SealSymPushSheetA` + exact `S.sphere.framing` formulas.
   - `swarmV5Seal_symCapB_sign_eq` & `swarmV5Seal_symCapA_sign_eq`: exact opposite orientation signs
     (`+1` vs `-1` on Cap B; `-1` vs `+1` on Cap A) via exact 2×2 Jacobian determinants.
   - `swarmV5Seal_sym_pushoff_ribbonB_homotopy` & `swarmV5Seal_sym_pushoff_ribbonA_homotopy`:
     black-box lift of `Part1D`'s `swarmW13_sym_ribbon{B,A}_homotopy` to arbitrary constant pushoff
     `off : ClosedD2`, arbitrary endpoints `u₁⁺, u₁⁻`, and arbitrary excised pole `u_exc`
     (`u_exc.1 0 > 1/2`), producing exact `whitneySegLoop` filling discs avoiding `Obs` with
     `HasControlDiameter r η_fill`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Uniform Local Injectivity & 2-Parameter Constant-Offset Disc Stability -/

section TwoDiscConstOffsetStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compact non-intersection persists under small uniform normal shifts `(w₁, w₂)`. -/
private lemma swarmV5Seal_compact_compl_disj_c0
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ : X × Euc 2 → M} {F₂ : Y × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_XY : Set (X × Y)} (hK : IsCompact K_XY)
    (h0 : ∀ z ∈ K_XY, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K_XY, ∀ w₁ w₂ : Euc 2, ‖w₁‖ < ε → ‖w₂‖ < ε →
      F₁ (z.1, w₁) ≠ F₂ (z.2, w₂) := by
  classical
  let G : (X × Y) × (Euc 2 × Euc 2) → M × M := fun p => (F₁ (p.1.1, p.2.1), F₂ (p.1.2, p.2.2))
  have hG : Continuous G :=
    (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen (G ⁻¹' (Set.diagonal M)ᶜ) := isClosed_diagonal.isOpen_compl.preimage hG
  have hpt : ∀ z ∈ K_XY, ∃ (U : Set (X × Y)) (δ : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < δ ∧
      ∀ w ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < δ → ‖v₂‖ < δ → F₁ (w.1, v₁) ≠ F₂ (w.2, v₂) := fun z hz => by
    obtain ⟨U, V, hU, hV, hzU, h0V, hUV⟩ :=
      isOpen_prod_iff.mp hopen z ((0 : Euc 2), (0 : Euc 2)) (h0 z hz)
    obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV (0, 0) h0V
    refine ⟨U, δ, hU, hzU, hδ0, fun w hw v₁ v₂ hv₁ hv₂ => ?_⟩
    have hv : (v₁, v₂) ∈ V := hδV (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]; exact max_lt hv₁ hv₂))
    exact hUV (show (w, (v₁, v₂)) ∈ U ×ˢ V from ⟨hw, hv⟩)
  choose U δ hU hzU hδ0 hspec using fun z : K_XY => hpt z.1 z.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne : t.Nonempty
  · refine ⟨t.inf' hne δ, (Finset.lt_inf'_iff hne).mpr fun z _ => hδ0 z,
      fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (ht hz)
    exact hspec w z hzw v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le δ hwt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le δ hwt))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun z hz _ _ _ _ => ?_⟩
    have := ht hz; simp [hne] at this

omit [SecondCountableTopology M] in
/-- **Uniform Near-Diagonal Injectivity of `D.framing`**:
For any `D : CInfFramedDisc b`, there exists `δ > 0` such that `D.framing (u₁, w₁) = D.framing (u₂, w₂)`
with `dist u₁.1 u₂.1 < δ`, `‖w₁.1‖ < δ`, `‖w₂.1‖ < δ` forces `u₁ = u₂ ∧ w₁ = w₂`. -/
lemma swarmV5Seal_disc_framing_diag_inj
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u₁ u₂ w₁ w₂ : ClosedD2),
        dist u₁.1 u₂.1 < δ → ‖(w₁ : Euc 2)‖ < δ → ‖(w₂ : Euc 2)‖ < δ →
        D.framing (u₁, w₁) = D.framing (u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hloc : ∀ u : ClosedD2, ∃ r : ℝ, 0 < r ∧
      ∀ (a₁ a₂ w₁ w₂ : ClosedD2),
        dist a₁.1 u.1 < r → dist a₂.1 u.1 < r → ‖(w₁ : Euc 2)‖ < r → ‖(w₂ : Euc 2)‖ < r →
        D.framing (a₁, w₁) = D.framing (a₂, w₂) → a₁ = a₂ ∧ w₁ = w₂ := fun u => by
    obtain ⟨U, hU, hInj⟩ := D.locally_injective (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr_pos, fun a₁ a₂ w₁ w₂ ha₁ ha₂ hw₁ hw₂ hEq => ?_⟩
    have hm1 : (a₁, w₁) ∈ U := hr_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_zero_right]
      exact max_lt ha₁ hw₁))
    have hm2 : (a₂, w₂) ∈ U := hr_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, dist_zero_right]
      exact max_lt ha₂ hw₂))
    have hp := hInj hm1 hm2 hEq
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  choose r hr_pos hr_inj using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun u : ClosedD2 => Metric.ball u (r u / 2))
    (fun _ => Metric.isOpen_ball)
    (fun u _ => Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos (hr_pos u))⟩)
  have hne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ht (Set.mem_univ (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))
    simp [h] at this
  let δ : ℝ := t.inf' hne (fun u => r u / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun u _ => half_pos (hr_pos u)
  refine ⟨δ, hδ_pos, fun u₁ u₂ w₁ w₂ h12 hw₁ hw₂ hEq => ?_⟩
  obtain ⟨u₀, hu₀t, hu₁_b⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ u₁))
  have hδ_le : δ ≤ r u₀ / 2 := Finset.inf'_le (fun u => r u / 2) hu₀t
  have h1 : dist u₁.1 u₀.1 < r u₀ / 2 := by simpa [Metric.mem_ball, Subtype.dist_eq] using hu₁_b
  have h2 : dist u₂.1 u₀.1 < r u₀ :=
    (dist_triangle u₂.1 u₁.1 u₀.1).trans_lt (by rw [dist_comm u₂.1 u₁.1]; linarith)
  exact hr_inj u₀ u₁ u₂ w₁ w₂ (by linarith) h2 (by linarith) (by linarith) hEq

omit [SecondCountableTopology M] in
/-- **Uniform Near-Diagonal Injectivity of `G.framing`** on `SphereS2`:
there exists `δ > 0` such that `G.framing (q₁, w₁) = G.framing (q₂, w₂)` with
`dist q₁ q₂ < δ`, `‖w₁‖ < δ`, `‖w₂‖ < δ` forces `q₁ = q₂ ∧ w₁ = w₂`. -/
lemma swarmV5Seal_sphere_framing_diag_inj
    {K : Set M} (G : CInfFramedSphere M K) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (q₁ q₂ : SphereS2) (w₁ w₂ : ClosedD2),
        dist q₁ q₂ < δ → ‖(w₁ : Euc 2)‖ < δ → ‖(w₂ : Euc 2)‖ < δ →
        G.framing (q₁, w₁) = G.framing (q₂, w₂) → q₁ = q₂ ∧ w₁ = w₂ := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hloc : ∀ q : SphereS2, ∃ r : ℝ, 0 < r ∧
      ∀ (a₁ a₂ : SphereS2) (w₁ w₂ : ClosedD2),
        dist a₁ q < r → dist a₂ q < r → ‖(w₁ : Euc 2)‖ < r → ‖(w₂ : Euc 2)‖ < r →
        G.framing (a₁, w₁) = G.framing (a₂, w₂) → a₁ = a₂ ∧ w₁ = w₂ := fun q => by
    obtain ⟨U, hU, hInj⟩ := G.locally_injective (q, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr_pos, fun a₁ a₂ w₁ w₂ ha₁ ha₂ hw₁ hw₂ hEq => ?_⟩
    have hm1 : (a₁, w₁) ∈ U := hr_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]
      exact max_lt ha₁ (by simpa [Subtype.dist_eq, dist_zero_right] using hw₁)))
    have hm2 : (a₂, w₂) ∈ U := hr_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]
      exact max_lt ha₂ (by simpa [Subtype.dist_eq, dist_zero_right] using hw₂)))
    have hp := hInj hm1 hm2 hEq
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  choose r hr_pos hr_inj using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun q : SphereS2 => Metric.ball q (r q / 2))
    (fun _ => Metric.isOpen_ball)
    (fun q _ => Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (half_pos (hr_pos q))⟩)
  have hne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ht (Set.mem_univ symHitPole)
    simp [h] at this
  let δ : ℝ := t.inf' hne (fun q => r q / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun q _ => half_pos (hr_pos q)
  refine ⟨δ, hδ_pos, fun q₁ q₂ w₁ w₂ h12 hw₁ hw₂ hEq => ?_⟩
  obtain ⟨q₀, hq₀t, hq₁_b⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q₁))
  have hδ_le : δ ≤ r q₀ / 2 := Finset.inf'_le (fun q => r q / 2) hq₀t
  have h1 : dist q₁ q₀ < r q₀ / 2 := Metric.mem_ball.mp hq₁_b
  have h2 : dist q₂ q₀ < r q₀ :=
    (dist_triangle q₂ q₁ q₀).trans_lt (by rw [dist_comm q₂ q₁]; linarith)
  exact hr_inj q₀ q₁ q₂ w₁ w₂ (by linarith) h2 (by linarith) (by linarith) hEq

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Local Convex Chart Ball Avoiding Closed `Obs` with Control Diameter `< η_loc`**:
Given continuous `r : M → HalfLine`, closed `Obs`, and `m₀ ∉ Obs`, produces `R > 0` such that
`B := (chartAt Euc4 m₀).symm '' Metric.closedBall (chartAt Euc4 m₀ m₀) R` stays in
`(chartAt Euc4 m₀).source`, avoids `Obs`, and has `HasControlDiameter r η_loc B`! -/
lemma swarmV5Seal_exists_small_convex_chartBall
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs : Set M} (hObs : IsClosed Obs) {m₀ : M} (hm₀ : m₀ ∉ Obs) :
    ∃ (R : ℝ), 0 < R ∧
      Metric.closedBall (chartAt Euc4 m₀ m₀) R ⊆ (chartAt Euc4 m₀).target ∧
      Disjoint ((chartAt Euc4 m₀).symm '' Metric.closedBall (chartAt Euc4 m₀ m₀) R) Obs ∧
      HasControlDiameter r η_loc
        ((chartAt Euc4 m₀).symm '' Metric.closedBall (chartAt Euc4 m₀ m₀) R) := by
  let e := chartAt Euc4 m₀
  let y₀ : Euc4 := e m₀
  have hη₀ : 0 < η_loc (r m₀) := η_loc.pos (r m₀)
  let V : Set M := Obsᶜ ∩ {m : M | η_loc (r m₀) / 2 < η_loc (r m) ∧ dist (r m) (r m₀) < η_loc (r m₀) / 4}
  have hV_open : IsOpen V :=
    hObs.isOpen_compl.inter
      ((isOpen_lt continuous_const (η_loc.continuous_toFun.comp hr_cont)).inter
        (isOpen_lt (hr_cont.dist continuous_const) continuous_const))
  have hm₀_V : m₀ ∈ V := ⟨hm₀, by linarith, by rw [dist_self]; positivity⟩
  have hU_open : IsOpen (e.target ∩ e.symm ⁻¹' V) := by
    have hcont : ContinuousOn e.symm e.target := e.continuousOn_symm
    rw [Metric.isOpen_iff]
    intro y ⟨hyT, hyV⟩
    have hnhds : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 y :=
      Filter.inter_mem (e.open_target.mem_nhds hyT)
        ((hcont.continuousAt (e.open_target.mem_nhds hyT)).preimage_mem_nhds (hV_open.mem_nhds hyV))
    exact Metric.mem_nhds_iff.mp hnhds
  have hy₀_in : y₀ ∈ e.target ∩ e.symm ⁻¹' V :=
    ⟨mem_chart_target Euc4 m₀, by simpa [y₀, e, e.left_inv (mem_chart_source Euc4 m₀)] using hm₀_V⟩
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀_in
  let R : ℝ := R₀ / 2
  have hR_pos : 0 < R := half_pos hR₀_pos
  have hcl_sub : Metric.closedBall y₀ R ⊆ e.target ∩ e.symm ⁻¹' V :=
    (Metric.closedBall_subset_ball (by dsimp only [R]; linarith)).trans hR₀_sub
  refine ⟨R, hR_pos, hcl_sub.trans Set.inter_subset_left, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hO
    exact (hcl_sub hy).2.1 hO
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have h1 := (hcl_sub hy₁).2.2
    have h2 := (hcl_sub hy₂).2.2
    have htri : dist (r (e.symm y₁)) (r (e.symm y₂)) ≤
        dist (r (e.symm y₁)) (r m₀) + dist (r m₀) (r (e.symm y₂)) := dist_triangle _ _ _
    rw [dist_comm (r m₀)] at htri
    linarith [h1.1, h1.2, h2.2]

omit [SecondCountableTopology M] in
/-- **2-Parameter Constant-Offset Disc Transverse Stability (Distinct Discs `D₁, D₂`)**:
Given regular framed discs `D₁, D₂` whose core intersections lie strictly in
`ball 0 r₁ × ball 0 r₂` (`0 < r₁, r₂ ≤ 1`), are transverse, and avoid closed `Obs`, produces:
- outer box radius `r_box > 0`, shrunk inner hit radius `r_in = min (r_box / 256) (1 / 256)`, and `δ_off > 0`,
- pairwise-disjoint outer boxes `closedBall p.1 r_box ×ˢ closedBall p.2 r_box` around each core hit
  `p ∈ S_core` (finite!),
- for ALL constant offsets `w₁, w₂ : ClosedD2` with `‖w₁‖, ‖w₂‖ < δ_off`, a unique transverse
  intersection `(u₁, u₂)` inside `closedBall p.1 r_box ×ˢ closedBall p.2 r_box` (actually lying inside
  `ball p.1 r_in ×ˢ ball p.2 r_in`!) with the **exact same `manifoldTransverseSign4D`**
  (and NO intersections outside `⋃ p, ball p.1 r_in ×ˢ ball p.2 r_in` on `closedBall 0 r₁ × closedBall 0 r₂`!),
- AND for ANY `p ∈ S_core`, `w₁p, w₁m, w₂` (`‖·‖ < δ_off`), `u₁p, u₁m ∈ closedBall p.1 r_box`,
  and ANY continuous curve `u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)` staying inside `closedBall p.2 r_box`
  with matching endpoints, an explicit endpoint-preserving `SwarmW09BSegHomotopy` avoiding `Obs`
  with `HasControlDiameter r η_loc`! -/
theorem swarmV5Seal_twoDisc_constOffset_stability_ne
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs K : Set M} (hObs : IsClosed Obs)
    {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hD₁_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)))
    {r₁ r₂ : ℝ} (_hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ 1) (_hr₂_pos : 0 < r₂) (hr₂_le : r₂ ≤ 1)
    (hHit_int : ∀ x y : ClosedD2, D₁.core x = D₂.core y → ‖(x : Euc 2)‖ < r₁ ∧ ‖(y : Euc 2)‖ < r₂)
    (hHit_tr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) x.1 y.1)
    (hHit_obs : ∀ x y : ClosedD2, D₁.core x = D₂.core y → D₁.core x ∉ Obs) :
    let S_core : Set (ClosedD2 × ClosedD2) := {p | D₁.core p.1 = D₂.core p.2}
    S_core.Finite ∧
    ∃ (r_box r_in δ_off : ℝ), 0 < r_box ∧ 0 < r_in ∧ r_in ≤ r_box / 256 ∧ r_in ≤ 1 / 256 ∧
      0 < δ_off ∧ δ_off ≤ 1 / 4 ∧
      (∀ p ∈ S_core, ‖(p.1 : Euc 2)‖ + r_box < r₁ ∧ ‖(p.2 : Euc 2)‖ + r_box < r₂) ∧
      (∀ p₁ ∈ S_core, ∀ p₂ ∈ S_core, p₁ ≠ p₂ →
        Disjoint (Metric.closedBall p₁.1.1 r_box ×ˢ Metric.closedBall p₁.2.1 r_box)
                 (Metric.closedBall p₂.1.1 r_box ×ˢ Metric.closedBall p₂.2.1 r_box)) ∧
      (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        (∀ (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ ≤ r₁ → ‖(u₂ : Euc 2)‖ ≤ r₂ →
          D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) →
          ∃ p ∈ S_core, u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in) ∧
        (∀ p ∈ S_core, ∃ (u₁ u₂ : ClosedD2),
          u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in ∧
          D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) ∧
          manifoldTransverseSign4D orient
            (fun x => D₁.extMap (euc2ProdToEuc4 (x, w₁.1)))
            (fun y => D₂.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1 p.2.1 ∧
          ∀ (v₁ v₂ : ClosedD2),
            v₁.1 ∈ Metric.closedBall p.1.1 r_box → v₂.1 ∈ Metric.closedBall p.2.1 r_box →
            D₁.framing (v₁, w₁) = D₂.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂)) ∧
      (∀ p ∈ S_core, ∀ (w₁p w₁m w₂ : ClosedD2),
        ‖(w₁p : Euc 2)‖ < δ_off → ‖(w₁m : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        ∀ (u₁p u₁m : ClosedD2) (u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)),
        u₁p.1 ∈ Metric.closedBall p.1.1 r_box → u₁m.1 ∈ Metric.closedBall p.1.1 r_box →
        (∀ t : Set.Icc (0 : ℝ) 1, (u₂ t).1 ∈ Metric.closedBall p.2.1 r_box) →
        D₁.framing (u₁p, w₁p) = D₂.framing (u₂ swarmUnitI0, w₂) →
        D₁.framing (u₁m, w₁m) = D₂.framing (u₂ swarmUnitI1, w₂) →
        ∃ H : SwarmW09BSegHomotopy M
          (D₁.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m)))
          (D₂.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))),
          Disjoint (Set.range H.toContinuousMap) Obs ∧
          HasControlDiameter r η_loc (Set.range H.toContinuousMap)) := by
  classical
  intro S_core
  have hS_fin : S_core.Finite :=
    (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      D₁ hD₁_bij D₂
      (fun x y hEq => ⟨(hHit_int x y hEq).1.trans_le hr₁_le, (hHit_int x y hEq).2.trans_le hr₂_le⟩)
      (fun x y hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (hHit_tr x y))).1
  refine ⟨hS_fin, ?_⟩
  have : Fintype S_core := hS_fin.fintype
  -- Per-hit local data: stability `(ρ_p, ε_p)` + convex chart ball `(R_p)` + continuous preimage radius `r_ch, δ_ch`
  have hper : ∀ p : S_core,
      ∃ (ρ_p ε_p R_p : ℝ), 0 < ρ_p ∧ 0 < ε_p ∧ 0 < R_p ∧
        ‖(p.1.1 : Euc 2)‖ + ρ_p < r₁ ∧ ‖(p.1.2 : Euc 2)‖ + ρ_p < r₂ ∧
        Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) R_p ⊆ (chartAt Euc4 (D₁.core p.1.1)).target ∧
        Disjoint ((chartAt Euc4 (D₁.core p.1.1)).symm '' Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) R_p) Obs ∧
        HasControlDiameter r η_loc ((chartAt Euc4 (D₁.core p.1.1)).symm '' Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) R_p) ∧
        (∀ (u₁ w₁ : ClosedD2), u₁.1 ∈ Metric.closedBall p.1.1.1 ρ_p → ‖(w₁ : Euc 2)‖ < ε_p →
          D₁.framing (u₁, w₁) ∈ (chartAt Euc4 (D₁.core p.1.1)).source ∧
          chartAt Euc4 (D₁.core p.1.1) (D₁.framing (u₁, w₁)) ∈ Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) R_p) ∧
        (∀ (u₂ w₂ : ClosedD2), u₂.1 ∈ Metric.closedBall p.1.2.1 ρ_p → ‖(w₂ : Euc 2)‖ < ε_p →
          D₂.framing (u₂, w₂) ∈ (chartAt Euc4 (D₁.core p.1.1)).source ∧
          chartAt Euc4 (D₁.core p.1.1) (D₂.framing (u₂, w₂)) ∈ Metric.closedBall (chartAt Euc4 (D₁.core p.1.1) (D₁.core p.1.1)) R_p) ∧
        (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < ε_p → ‖(w₂ : Euc 2)‖ < ε_p →
          ∃ (u₁ u₂ : ClosedD2),
            u₁.1 ∈ Metric.ball p.1.1.1 ρ_p ∧ u₂.1 ∈ Metric.ball p.1.2.1 ρ_p ∧
            D₁.framing (u₁, w₁) = D₂.framing (u₂, w₂) ∧
            manifoldTransverseSign4D orient
              (fun x => D₁.extMap (euc2ProdToEuc4 (x, w₁.1)))
              (fun y => D₂.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1.1 p.1.2.1 ∧
            ∀ (v₁ v₂ : ClosedD2),
              v₁.1 ∈ Metric.closedBall p.1.1.1 ρ_p → v₂.1 ∈ Metric.closedBall p.1.2.1 ρ_p →
              D₁.framing (v₁, w₁) = D₂.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂) := by
    intro p
    let m₀ := D₁.core p.1.1
    let e := chartAt Euc4 m₀
    obtain ⟨R_p, hRp_pos, hRp_tgt, hRp_obs, hRp_sm⟩ :=
      swarmV5Seal_exists_small_convex_chartBall hr_cont hObs (hHit_obs p.1.1 p.1.2 p.2)
    have hEq_euc : D₁.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = D₂.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      simpa [handleToEuc4] using (D₁.extMap_eq (p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (p.2.trans (D₂.extMap_eq (p.1.2, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hsgn_ne : manifoldTransverseSign4D orient
        (fun u => D₁.extMap (euc2ProdToEuc4 (u, 0)))
        (fun v => D₂.extMap (euc2ProdToEuc4 (v, 0))) p.1.1.1 p.1.2.1 ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_euc).mpr (hHit_tr p.1.1 p.1.2)
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
        D₁.contMDiff_extMap D₂.contMDiff_extMap hEq_euc hsgn_ne
    -- Open neighborhood `W_ch = e.source ∩ e ⁻¹' ball (e m₀) R_p`
    let W_ch : Set M := e.source ∩ e ⁻¹' Metric.ball (e m₀) R_p
    have hWch_open : IsOpen W_ch := by
      rw [Metric.isOpen_iff]
      intro x ⟨hxS, hxB⟩
      exact Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_source.mem_nhds hxS)
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hxS)).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hxB)))
    have hm₀_W : m₀ ∈ W_ch := ⟨mem_chart_source Euc4 m₀, Metric.mem_ball_self hRp_pos⟩
    have h1_nhds : (fun q : Euc 2 × Euc 2 => D₁.extMap (euc2ProdToEuc4 q)) ⁻¹' W_ch ∈ 𝓝 (p.1.1.1, (0 : Euc 2)) :=
      (D₁.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous).continuousAt.preimage_mem_nhds
        (hWch_open.mem_nhds (by
          change D₁.extMap (handleToEuc4 (p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ W_ch
          rw [D₁.extMap_eq]; exact hm₀_W))
    have h2_nhds : (fun q : Euc 2 × Euc 2 => D₂.extMap (euc2ProdToEuc4 q)) ⁻¹' W_ch ∈ 𝓝 (p.1.2.1, (0 : Euc 2)) :=
      (D₂.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous).continuousAt.preimage_mem_nhds
        (hWch_open.mem_nhds (by
          change D₂.extMap (handleToEuc4 (p.1.2, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ W_ch
          rw [D₂.extMap_eq]; change D₂.core p.1.2 ∈ W_ch; rw [← p.2]; exact hm₀_W))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp h1_nhds
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp h2_nhds
    have hint := hHit_int p.1.1 p.1.2 p.2
    let ρ_p : ℝ := min (min ρ_st (min ((r₁ - ‖(p.1.1 : Euc 2)‖) / 2) ((r₂ - ‖(p.1.2 : Euc 2)‖) / 2)))
      (min (δ₁ / 2) (δ₂ / 2))
    have hρp_pos : 0 < ρ_p :=
      lt_min (lt_min hρ_st (lt_min (by linarith [hint.1]) (by linarith [hint.2])))
        (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
    have hρp_le_st : ρ_p ≤ ρ_st := (min_le_left _ _).trans (min_le_left _ _)
    have hρp_r1 : ‖(p.1.1 : Euc 2)‖ + ρ_p < r₁ := by
      have : ρ_p ≤ (r₁ - ‖(p.1.1 : Euc 2)‖) / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hint.1]
    have hρp_r2 : ‖(p.1.2 : Euc 2)‖ + ρ_p < r₂ := by
      have : ρ_p ≤ (r₂ - ‖(p.1.2 : Euc 2)‖) / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hint.2]
    have hρp_δ1 : ρ_p < δ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
    have hρp_δ2 : ρ_p < δ₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₂_pos)
    -- Shrink `ε_p` so the unique hit in `ball ρ_st` actually lies inside `ball ρ_p` (compact annulus exclusion!)
    let K_ann : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \
        (Metric.ball p.1.1.1 ρ_p ×ˢ Metric.ball p.1.2.1 ρ_p)
    have hKann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hKann_ne : ∀ z ∈ K_ann, D₁.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨q, _, _, _, _, hq_uniq⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hz_eq : z = (p.1.1.1, p.1.2.1) :=
        (hq_uniq z hz.1.1 hz.1.2 hEqz).trans
          (hq_uniq (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq_euc).symm
      exact hz.2 (hz_eq ▸ ⟨Metric.mem_ball_self hρp_pos, Metric.mem_ball_self hρp_pos⟩)
    obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmV5Seal_compact_compl_disj_c0
      (F₁ := fun zv : Euc 2 × Euc 2 => D₁.extMap (euc2ProdToEuc4 zv))
      (F₂ := fun zv : Euc 2 × Euc 2 => D₂.extMap (euc2ProdToEuc4 zv))
      (D₁.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      (D₂.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      hKann_cpt hKann_ne
    let ε_p : ℝ := min (min ε_st ε_ann) (min δ₁ δ₂)
    have hεp_pos : 0 < ε_p := lt_min (lt_min hε_st hε_ann_pos) (lt_min hδ₁_pos hδ₂_pos)
    refine ⟨ρ_p, ε_p, R_p, hρp_pos, hεp_pos, hRp_pos, hρp_r1, hρp_r2, hRp_tgt, hRp_obs, hRp_sm,
      ?_, ?_, ?_⟩
    · intro u₁ w₁ hu₁ hw₁
      have hm : (u₁.1, w₁.1) ∈ Metric.ball (p.1.1.1, (0 : Euc 2)) δ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
        exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hu₁) hρp_δ1)
          (lt_of_lt_of_le hw₁ ((min_le_right _ _).trans (min_le_left _ _)))
      have hw := hδ₁_sub hm
      rw [← D₁.extMap_eq (u₁, w₁)]
      exact ⟨hw.1, Metric.ball_subset_closedBall hw.2⟩
    · intro u₂ w₂ hu₂ hw₂
      have hm : (u₂.1, w₂.1) ∈ Metric.ball (p.1.2.1, (0 : Euc 2)) δ₂ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
        exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hu₂) hρp_δ2)
          (lt_of_lt_of_le hw₂ ((min_le_right _ _).trans (min_le_right _ _)))
      have hw := hδ₂_sub hm
      rw [← D₂.extMap_eq (u₂, w₂)]
      exact ⟨hw.1, Metric.ball_subset_closedBall hw.2⟩
    · intro w₁ w₂ hw₁ hw₂
      have hw₁_st : ‖(w₁ : Euc 2)‖ < ε_st := lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_left _ _))
      have hw₂_st : ‖(w₂ : Euc 2)‖ < ε_st := lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_left _ _))
      have hw₁_ann : ‖(w₁ : Euc 2)‖ < ε_ann := lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_right _ _))
      have hw₂_ann : ‖(w₂ : Euc 2)‖ < ε_ann := lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨q, hq1_st, hq2_st, hq_eq, hq_sgn, hq_uniq⟩ :=
        hstab (fun _ => w₁.1) (fun _ => w₂.1) contDiff_const contDiff_const
          (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hw₁_st, hε_st⟩)
          (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hw₂_st, hε_st⟩)
      have hq_in_p : q.1 ∈ Metric.ball p.1.1.1 ρ_p ∧ q.2 ∈ Metric.ball p.1.2.1 ρ_p := by
        by_contra hnot
        exact hε_ann_spec q ⟨⟨Metric.ball_subset_closedBall hq1_st, Metric.ball_subset_closedBall hq2_st⟩, hnot⟩
          w₁.1 w₂.1 hw₁_ann hw₂_ann hq_eq
      have hq1_cl : q.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have htri : ‖q.1‖ ≤ ‖q.1 - p.1.1.1‖ + ‖p.1.1.1‖ := by
          have := norm_add_le (q.1 - p.1.1.1) p.1.1.1; simpa using this
        have hlt : ‖q.1 - p.1.1.1‖ < ρ_p := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in_p.1
        linarith [hρp_r1, hr₁_le])
      have hq2_cl : q.2 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have htri : ‖q.2‖ ≤ ‖q.2 - p.1.2.1‖ + ‖p.1.2.1‖ := by
          have := norm_add_le (q.2 - p.1.2.1) p.1.2.1; simpa using this
        have hlt : ‖q.2 - p.1.2.1‖ < ρ_p := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in_p.2
        linarith [hρp_r2, hr₂_le])
      let u₁ : ClosedD2 := ⟨q.1, hq1_cl⟩
      let u₂ : ClosedD2 := ⟨q.2, hq2_cl⟩
      refine ⟨u₁, u₂, hq_in_p.1, hq_in_p.2, ?_, hq_sgn, fun v₁ v₂ hv₁ hv₂ hvEq => ?_⟩
      · rw [← D₁.extMap_eq (u₁, w₁), ← D₂.extMap_eq (u₂, w₂)]; exact hq_eq
      · have hvEq' : D₁.extMap (euc2ProdToEuc4 (v₁.1, w₁.1)) = D₂.extMap (euc2ProdToEuc4 (v₂.1, w₂.1)) := by
          simpa [handleToEuc4] using (D₁.extMap_eq (v₁, w₁)).trans (hvEq.trans (D₂.extMap_eq (v₂, w₂)).symm)
        have hq' := hq_uniq (v₁.1, v₂.1) (Metric.closedBall_subset_closedBall hρp_le_st hv₁)
          (Metric.closedBall_subset_closedBall hρp_le_st hv₂) hvEq'
        exact ⟨Subtype.ext (congrArg Prod.fst hq'), Subtype.ext (congrArg Prod.snd hq')⟩
  choose ρ_p ε_p R_p hρp_pos hεp_pos hRp_pos hρp_r1 hρp_r2 hRp_tgt hRp_obs hRp_sm hch1 hch2 hloc_st using hper
  -- Pairwise separation of core hits `p₁ ≠ p₂ ∈ S_core`
  let sepFn : S_core × S_core → ℝ := fun q =>
    if q.1 = q.2 then 1 else dist q.1.1 q.2.1 / 3
  have hsep_pos : ∀ q : S_core × S_core, 0 < sepFn q := fun q => by
    dsimp only [sepFn]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun h1 => h (Subtype.ext h1)) (by norm_num)
  have hfold_min : ∀ {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ), 0 < c → (∀ a, 0 < f a) →
      ∃ m : ℝ, 0 < m ∧ m ≤ c ∧ ∀ a, m ≤ f a := by
    intro α _ c f hc hf
    have hgen : ∀ s : Finset α, 0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ a ∈ s, s.fold min c f ≤ f a := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact ⟨hc, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | cons a s ha ih =>
        rw [Finset.fold_cons]
        refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb => ?_⟩
        rcases Finset.mem_cons.mp hb with rfl | hbs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih.2.2 b hbs)
    obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
    exact ⟨Finset.univ.fold min c f, h1, h2, fun a => h3 a (Finset.mem_univ a)⟩
  obtain ⟨r_sep, hr_sep_pos, _, hr_sep_le⟩ :=
    hfold_min (α := S_core × S_core) 1 sepFn zero_lt_one hsep_pos
  obtain ⟨r_box, hr_box_pos, hr_box_le_sep, hr_box_le_ρ⟩ := hfold_min r_sep ρ_p hr_sep_pos hρp_pos
  let r_in : ℝ := min (r_box / 256) (1 / 256)
  have hr_in_pos : 0 < r_in := lt_min (by positivity) (by norm_num)
  have hr_in_le_box256 : r_in ≤ r_box / 256 := min_le_left _ _
  have hr_in_le_256 : r_in ≤ 1 / 256 := min_le_right _ _
  have hr_in_le_box : r_in ≤ r_box := hr_in_le_box256.trans (by linarith)
  -- Per-hit annulus exclusion `(closedBall p ρ_p) \ (ball p r_in)` so unique hit lands in `ball p r_in`!
  have hann_box : ∀ p : S_core, ∃ ε_b : ℝ, 0 < ε_b ∧
      ∀ (u₁ u₂ w₁ w₂ : ClosedD2),
        u₁.1 ∈ Metric.closedBall p.1.1.1 (ρ_p p) → u₂.1 ∈ Metric.closedBall p.1.2.1 (ρ_p p) →
        ¬ (u₁.1 ∈ Metric.ball p.1.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.1.2.1 r_in) →
        ‖(w₁ : Euc 2)‖ < ε_b → ‖(w₂ : Euc 2)‖ < ε_b →
        D₁.framing (u₁, w₁) ≠ D₂.framing (u₂, w₂) := fun p => by
    let K_b : Set (ClosedD2 × ClosedD2) :=
      ({u : ClosedD2 | u.1 ∈ Metric.closedBall p.1.1.1 (ρ_p p)} ×ˢ
        {v : ClosedD2 | v.1 ∈ Metric.closedBall p.1.2.1 (ρ_p p)}) \
      ({u : ClosedD2 | u.1 ∈ Metric.ball p.1.1.1 r_in} ×ˢ
        {v : ClosedD2 | v.1 ∈ Metric.ball p.1.2.1 r_in})
    have hKb_cpt : IsCompact K_b :=
      ((Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact.prod
        (Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact).diff
        ((Metric.isOpen_ball.preimage continuous_subtype_val).prod
          (Metric.isOpen_ball.preimage continuous_subtype_val))
    have hKb_ne : ∀ z ∈ K_b,
        D₁.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
      intro z hz hEqz
      have hEqc : D₁.framing (z.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
          D₂.framing (z.2, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← D₁.extMap_eq, ← D₂.extMap_eq]; exact hEqz
      obtain ⟨u₁₀, u₂₀, _, _, _, _, huniq0⟩ := hloc_st p ⟨0, mem_closedBall_self zero_le_one⟩
        ⟨0, mem_closedBall_self zero_le_one⟩ (by simpa using hεp_pos p) (by simpa using hεp_pos p)
      have hzp := huniq0 z.1 z.2 hz.1.1 hz.1.2 hEqc
      have hpp := huniq0 p.1.1 p.1.2 (mem_closedBall_self (hρp_pos p).le) (mem_closedBall_self (hρp_pos p).le) p.2
      have hz1 : z.1 = p.1.1 := hzp.1.trans hpp.1.symm
      have hz2 : z.2 = p.1.2 := hzp.2.trans hpp.2.symm
      exact hz.2 ⟨by rw [hz1]; exact Metric.mem_ball_self hr_in_pos,
                  by rw [hz2]; exact Metric.mem_ball_self hr_in_pos⟩
    obtain ⟨ε_b, hεb_pos, hεb_spec⟩ := swarmV5Seal_compact_compl_disj_c0
      (F₁ := fun zv : ClosedD2 × Euc 2 => D₁.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (F₂ := fun zv : ClosedD2 × Euc 2 => D₂.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (D₁.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (D₂.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hKb_cpt hKb_ne
    refine ⟨ε_b, hεb_pos, fun u₁ u₂ w₁ w₂ h1 h2 hnot hw₁ hw₂ hEq => ?_⟩
    exact hεb_spec (u₁, u₂) ⟨⟨h1, h2⟩, hnot⟩ w₁.1 w₂.1 hw₁ hw₂
      (by change D₁.extMap (handleToEuc4 (u₁, w₁)) = D₂.extMap (handleToEuc4 (u₂, w₂)); rw [D₁.extMap_eq (u₁, w₁), D₂.extMap_eq (u₂, w₂)]; exact hEq)
  choose ε_box hεbox_pos hεbox_spec using hann_box
  -- Compact complement outside `⋃ p ∈ S_core, ball p.1 r_in ×ˢ ball p.2 r_in`
  let Dom : Set (ClosedD2 × ClosedD2) :=
    {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r₁} ×ˢ {v : ClosedD2 | ‖(v : Euc 2)‖ ≤ r₂}
  have hDom_cpt : IsCompact Dom :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.prod
      (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  let U_boxes : Set (ClosedD2 × ClosedD2) :=
    ⋃ p : S_core, {u : ClosedD2 | u.1 ∈ Metric.ball p.1.1.1 r_in} ×ˢ
                  {v : ClosedD2 | v.1 ∈ Metric.ball p.1.2.1 r_in}
  have hUboxes_open : IsOpen U_boxes := isOpen_iUnion fun p =>
    (Metric.isOpen_ball.preimage continuous_subtype_val).prod
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hRest_ne : ∀ z ∈ Dom \ U_boxes,
      D₁.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D₂.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEqz
    change D₁.extMap (handleToEuc4 (z.1, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D₂.extMap (handleToEuc4 (z.2, ⟨0, mem_closedBall_self zero_le_one⟩)) at hEqz
    rw [D₁.extMap_eq (z.1, ⟨0, mem_closedBall_self zero_le_one⟩),
        D₂.extMap_eq (z.2, ⟨0, mem_closedBall_self zero_le_one⟩)] at hEqz
    exact hz.2 (Set.mem_iUnion.mpr ⟨⟨z, hEqz⟩, Metric.mem_ball_self hr_in_pos, Metric.mem_ball_self hr_in_pos⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := swarmV5Seal_compact_compl_disj_c0
    (F₁ := fun zv : ClosedD2 × Euc 2 => D₁.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D₂.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D₁.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D₂.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (hDom_cpt.diff hUboxes_open) hRest_ne
  obtain ⟨δ_off, hδ_off_pos, hδ_off_le_min, hδ_off_le_both⟩ :=
    hfold_min (min (1 / 4 : ℝ) ε_rest) (fun p => min (ε_p p) (ε_box p))
      (lt_min (by norm_num) hε_rest_pos) (fun p => lt_min (hεp_pos p) (hεbox_pos p))
  have hδ_le_14 : δ_off ≤ 1 / 4 := hδ_off_le_min.trans (min_le_left _ _)
  have hδ_le_rest : δ_off ≤ ε_rest := hδ_off_le_min.trans (min_le_right _ _)
  have hδ_off_le_ε : ∀ p, δ_off ≤ ε_p p := fun p => (hδ_off_le_both p).trans (min_le_left _ _)
  have hδ_off_le_box : ∀ p, δ_off ≤ ε_box p := fun p => (hδ_off_le_both p).trans (min_le_right _ _)
  refine ⟨r_box, r_in, δ_off, hr_box_pos, hr_in_pos, hr_in_le_box256, hr_in_le_256,
    hδ_off_pos, hδ_le_14, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hle := hr_box_le_ρ ⟨p, hp⟩
    exact ⟨by linarith [hρp_r1 ⟨p, hp⟩], by linarith [hρp_r2 ⟨p, hp⟩]⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
    have hsep : r_box ≤ dist p₁ p₂ / 3 := by
      have h1 := hr_sep_le (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩)
      have hneq : (⟨p₁, hp₁⟩ : S_core) ≠ ⟨p₂, hp₂⟩ := fun h => hne (congrArg Subtype.val h)
      simp only [sepFn, hneq, ↓reduceIte] at h1
      exact hr_box_le_sep.trans h1
    have hd1 : dist p₁.1.1 p₂.1.1 ≤ 2 * r_box := by
      have htri := dist_triangle p₁.1.1 a p₂.1.1
      rw [dist_comm p₁.1.1 a] at htri
      linarith [Metric.mem_closedBall.mp ha1, Metric.mem_closedBall.mp ha2]
    have hd2 : dist p₁.2.1 p₂.2.1 ≤ 2 * r_box := by
      have htri := dist_triangle p₁.2.1 b p₂.2.1
      rw [dist_comm p₁.2.1 b] at htri
      linarith [Metric.mem_closedBall.mp hb1, Metric.mem_closedBall.mp hb2]
    have hdp : dist p₁ p₂ ≤ 2 * r_box := by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
      exact max_le hd1 hd2
    linarith
  · intro w₁ w₂ hw₁ hw₂
    constructor
    · intro u₁ u₂ hu₁ hu₂ hEq
      by_contra hnone
      push Not at hnone
      have hnotU : (u₁, u₂) ∉ U_boxes := by
        intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨p, h1, h2⟩
        exact hnone p.1 p.2 h1 h2
      exact hε_rest_spec (u₁, u₂) ⟨⟨hu₁, hu₂⟩, hnotU⟩ w₁.1 w₂.1
        (lt_of_lt_of_le hw₁ hδ_le_rest) (lt_of_lt_of_le hw₂ hδ_le_rest)
        (by change D₁.extMap (handleToEuc4 (u₁, w₁)) = D₂.extMap (handleToEuc4 (u₂, w₂)); rw [D₁.extMap_eq (u₁, w₁), D₂.extMap_eq (u₂, w₂)]; exact hEq)
    · intro p hp
      obtain ⟨u₁, u₂, hu₁_ρ, hu₂_ρ, hEq, hsgn, huniq⟩ := hloc_st ⟨p, hp⟩ w₁ w₂
        (lt_of_lt_of_le hw₁ (hδ_off_le_ε ⟨p, hp⟩)) (lt_of_lt_of_le hw₂ (hδ_off_le_ε ⟨p, hp⟩))
      have hin : u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in := by
        by_contra hnot
        exact hεbox_spec ⟨p, hp⟩ u₁ u₂ w₁ w₂
          (Metric.ball_subset_closedBall hu₁_ρ) (Metric.ball_subset_closedBall hu₂_ρ) hnot
          (lt_of_lt_of_le hw₁ (hδ_off_le_box ⟨p, hp⟩))
          (lt_of_lt_of_le hw₂ (hδ_off_le_box ⟨p, hp⟩)) hEq
      refine ⟨u₁, u₂, hin.1, hin.2, hEq, hsgn, fun v₁ v₂ hv₁ hv₂ hvEq => ?_⟩
      exact huniq v₁ v₂ (Metric.closedBall_subset_closedBall (hr_box_le_ρ ⟨p, hp⟩) hv₁)
        (Metric.closedBall_subset_closedBall (hr_box_le_ρ ⟨p, hp⟩) hv₂) hvEq
  · intro p hp w₁p w₁m w₂ hw₁p hw₁m hw₂ u₁p u₁m u₂ hu₁p hu₁m hu₂ hEqp hEqm
    let e := chartAt Euc4 (D₁.core p.1)
    have hle := hr_box_le_ρ ⟨p, hp⟩
    have hεle := hδ_off_le_ε ⟨p, hp⟩
    let γ₁ : C(Set.Icc (0 : ℝ) 1, M) :=
      D₁.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m))
    let γ₂ : C(Set.Icc (0 : ℝ) 1, M) :=
      D₂.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))
    have hγ₁_in : ∀ t : Set.Icc (0 : ℝ) 1, γ₁ t ∈ e.source ∧
        e (γ₁ t) ∈ Metric.closedBall (e (D₁.core p.1)) (R_p ⟨p, hp⟩) := fun t => by
      have hu : (closedD2SegPath u₁p u₁m t).1 ∈ Metric.closedBall p.1.1 (ρ_p ⟨p, hp⟩) :=
        Metric.closedBall_subset_closedBall hle <|
          (convex_closedBall p.1.1 r_box) hu₁p hu₁m (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)
      have hw : ‖((closedD2SegPath w₁p w₁m t) : Euc 2)‖ < ε_p ⟨p, hp⟩ := by
        have h1 : ‖(w₁p : Euc 2)‖ < ε_p ⟨p, hp⟩ := lt_of_lt_of_le hw₁p hεle
        have h2 : ‖(w₁m : Euc 2)‖ < ε_p ⟨p, hp⟩ := lt_of_lt_of_le hw₁m hεle
        change ‖(1 - t.1) • (w₁p : Euc 2) + t.1 • (w₁m : Euc 2)‖ < ε_p ⟨p, hp⟩
        have htri := norm_add_le ((1 - t.1) • (w₁p : Euc 2)) (t.1 • (w₁m : Euc 2))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at htri
        by_cases ht0 : t.1 = 0
        · simp only [ht0, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at htri ⊢
          linarith
        · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have ha : (1 - t.1) * ‖(w₁p : Euc 2)‖ ≤ (1 - t.1) * ε_p ⟨p, hp⟩ :=
            mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr t.2.2)
          have hb : t.1 * ‖(w₁m : Euc 2)‖ < t.1 * ε_p ⟨p, hp⟩ := mul_lt_mul_of_pos_left h2 ht_pos
          linarith
      exact hch1 ⟨p, hp⟩ _ _ hu hw
    have hγ₂_in : ∀ t : Set.Icc (0 : ℝ) 1, γ₂ t ∈ e.source ∧
        e (γ₂ t) ∈ Metric.closedBall (e (D₁.core p.1)) (R_p ⟨p, hp⟩) := fun t =>
      hch2 ⟨p, hp⟩ (u₂ t) w₂ (Metric.closedBall_subset_closedBall hle (hu₂ t)) (lt_of_lt_of_le hw₂ hεle)
    let α₁ : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => e (γ₁ t), e.continuousOn.comp_continuous γ₁.continuous fun t => (hγ₁_in t).1⟩
    let α₂ : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => e (γ₂ t), e.continuousOn.comp_continuous γ₂.continuous fun t => (hγ₂_in t).1⟩
    have hH_euc_mem : ∀ q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        (1 - q.1.1) • α₁ q.2 + q.1.1 • α₂ q.2 ∈ Metric.closedBall (e (D₁.core p.1)) (R_p ⟨p, hp⟩) := fun q =>
      (convex_closedBall (e (D₁.core p.1)) (R_p ⟨p, hp⟩)) (hγ₁_in q.2).2 (hγ₂_in q.2).2
        (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 q.1.1)
    let H_map : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
      ⟨fun q => e.symm ((1 - q.1.1) • α₁ q.2 + q.1.1 • α₂ q.2),
        e.continuousOn_symm.comp_continuous
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (α₁.continuous.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (α₂.continuous.comp continuous_snd)))
          fun q => hRp_tgt ⟨p, hp⟩ (hH_euc_mem q)⟩
    have hEnd0 : γ₁ swarmUnitI0 = γ₂ swarmUnitI0 := by
      change D₁.framing (closedD2SegPath u₁p u₁m swarmUnitI0, closedD2SegPath w₁p w₁m swarmUnitI0) =
        D₂.framing (u₂ swarmUnitI0, w₂)
      rw [closedD2SegPath_zero, closedD2SegPath_zero]; exact hEqp
    have hEnd1 : γ₁ swarmUnitI1 = γ₂ swarmUnitI1 := by
      change D₁.framing (closedD2SegPath u₁p u₁m swarmUnitI1, closedD2SegPath w₁p w₁m swarmUnitI1) =
        D₂.framing (u₂ swarmUnitI1, w₂)
      rw [closedD2SegPath_one, closedD2SegPath_one]; exact hEqm
    let H : SwarmW09BSegHomotopy M γ₁ γ₂ := {
      toContinuousMap := H_map
      top_eq := fun t => by
        change e.symm ((1 - (0 : ℝ)) • e (γ₁ t) + (0 : ℝ) • e (γ₂ t)) = γ₁ t
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact e.left_inv (hγ₁_in t).1
      bot_eq := fun t => by
        change e.symm ((1 - (1 : ℝ)) • e (γ₁ t) + (1 : ℝ) • e (γ₂ t)) = γ₂ t
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact e.left_inv (hγ₂_in t).1
      left_eq := fun s => by
        change e.symm ((1 - s.1) • e (γ₁ swarmUnitI0) + s.1 • e (γ₂ swarmUnitI0)) = γ₁ swarmUnitI0
        rw [← hEnd0, ← add_smul, sub_add_cancel, one_smul]
        exact e.left_inv (hγ₁_in swarmUnitI0).1
      right_eq := fun s => by
        change e.symm ((1 - s.1) • e (γ₁ swarmUnitI1) + s.1 • e (γ₂ swarmUnitI1)) = γ₁ swarmUnitI1
        rw [← hEnd1, ← add_smul, sub_add_cancel, one_smul]
        exact e.left_inv (hγ₁_in swarmUnitI1).1 }
    have hH_sub : Set.range H.toContinuousMap ⊆
        e.symm '' Metric.closedBall (e (D₁.core p.1)) (R_p ⟨p, hp⟩) := by
      rintro _ ⟨q, rfl⟩; exact ⟨_, hH_euc_mem q, rfl⟩
    exact ⟨H, (hRp_obs ⟨p, hp⟩).mono_left hH_sub, (hRp_sm ⟨p, hp⟩).mono hH_sub⟩

omit [SecondCountableTopology M] in
/-- **2-Parameter Constant-Offset Disc Transverse Stability (Single Disc `D`, Self-Intersections)**:
Exact twin of `swarmV5Seal_twoDisc_constOffset_stability_ne` for off-diagonal self-intersections of `D`
under arbitrary small constant normal shifts `w₁, w₂` (handles BOTH `w₁ ≠ w₂` and `w₁ = w₂, u₁ ≠ u₂`!). -/
theorem swarmV5Seal_twoDisc_constOffset_stability_self
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr_cont : Continuous r) {η_loc : ControlRadius}
    {Obs K : Set M} (hObs : IsClosed Obs)
    {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {r₀ : ℝ} (_hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1)
    (hHit_int : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < r₀ ∧ ‖(y : Euc 2)‖ < r₀)
    (hHit_tr : ∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D D) x.1 y.1)
    (hHit_obs : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → D.core x ∉ Obs) :
    let S_self : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
    S_self.Finite ∧
    ∃ (r_box r_in δ_off : ℝ), 0 < r_box ∧ 0 < r_in ∧ r_in ≤ r_box / 256 ∧ r_in ≤ 1 / 256 ∧
      0 < δ_off ∧ δ_off ≤ 1 / 4 ∧
      (∀ p ∈ S_self, ‖(p.1 : Euc 2)‖ + r_box < r₀ ∧ ‖(p.2 : Euc 2)‖ + r_box < r₀ ∧
        Disjoint (Metric.closedBall p.1.1 r_box) (Metric.closedBall p.2.1 r_box)) ∧
      (∀ p₁ ∈ S_self, ∀ p₂ ∈ S_self, p₁ ≠ p₂ →
        Disjoint (Metric.closedBall p₁.1.1 r_box ×ˢ Metric.closedBall p₁.2.1 r_box)
                 (Metric.closedBall p₂.1.1 r_box ×ˢ Metric.closedBall p₂.2.1 r_box)) ∧
      (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        (∀ (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ ≤ r₀ → ‖(u₂ : Euc 2)‖ ≤ r₀ →
          (u₁ ≠ u₂ ∨ w₁ ≠ w₂) → D.framing (u₁, w₁) = D.framing (u₂, w₂) →
          ∃ p ∈ S_self, u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in) ∧
        (∀ p ∈ S_self, ∃ (u₁ u₂ : ClosedD2),
          u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in ∧ u₁ ≠ u₂ ∧
          D.framing (u₁, w₁) = D.framing (u₂, w₂) ∧
          manifoldTransverseSign4D orient
            (fun x => D.extMap (euc2ProdToEuc4 (x, w₁.1)))
            (fun y => D.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1 ∧
          ∀ (v₁ v₂ : ClosedD2),
            v₁.1 ∈ Metric.closedBall p.1.1 r_box → v₂.1 ∈ Metric.closedBall p.2.1 r_box →
            D.framing (v₁, w₁) = D.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂)) ∧
      (∀ p ∈ S_self, ∀ (w₁p w₁m w₂ : ClosedD2),
        ‖(w₁p : Euc 2)‖ < δ_off → ‖(w₁m : Euc 2)‖ < δ_off → ‖(w₂ : Euc 2)‖ < δ_off →
        ∀ (u₁p u₁m : ClosedD2) (u₂ : C(Set.Icc (0 : ℝ) 1, ClosedD2)),
        u₁p.1 ∈ Metric.closedBall p.1.1 r_box → u₁m.1 ∈ Metric.closedBall p.1.1 r_box →
        (∀ t : Set.Icc (0 : ℝ) 1, (u₂ t).1 ∈ Metric.closedBall p.2.1 r_box) →
        D.framing (u₁p, w₁p) = D.framing (u₂ swarmUnitI0, w₂) →
        D.framing (u₁m, w₁m) = D.framing (u₂ swarmUnitI1, w₂) →
        ∃ H : SwarmW09BSegHomotopy M
          (D.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m)))
          (D.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))),
          Disjoint (Set.range H.toContinuousMap) Obs ∧
          HasControlDiameter r η_loc (Set.range H.toContinuousMap)) := by
  classical
  intro S_self
  have hS_fin : S_self.Finite :=
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
      D hD_bij
      (fun x y hne hEq => ⟨(hHit_int x y hne hEq).1.trans_le hr₀_le, (hHit_int x y hne hEq).2.trans_le hr₀_le⟩)
      (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (hHit_tr x y hne))).1
  refine ⟨hS_fin, ?_⟩
  have : Fintype S_self := hS_fin.fintype
  obtain ⟨δ_diag, hδd_pos, hδd_inj⟩ := swarmV5Seal_disc_framing_diag_inj D
  have hS_sep_diag : ∀ p : S_self, δ_diag ≤ dist p.1.1.1 p.1.2.1 := fun p => by
    by_contra hlt; push Not at hlt
    have h0 : ‖((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) : Euc 2)‖ < δ_diag := by simpa using hδd_pos
    exact p.2.1 (hδd_inj p.1.1 p.1.2 _ _ hlt h0 h0 p.2.2).1
  have hper : ∀ p : S_self,
      ∃ (ρ_p ε_p R_p : ℝ), 0 < ρ_p ∧ 0 < ε_p ∧ 0 < R_p ∧
        ‖(p.1.1 : Euc 2)‖ + ρ_p < r₀ ∧ ‖(p.1.2 : Euc 2)‖ + ρ_p < r₀ ∧
        Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) R_p ⊆ (chartAt Euc4 (D.core p.1.1)).target ∧
        Disjoint ((chartAt Euc4 (D.core p.1.1)).symm '' Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) R_p) Obs ∧
        HasControlDiameter r η_loc ((chartAt Euc4 (D.core p.1.1)).symm '' Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) R_p) ∧
        (∀ (u₁ w₁ : ClosedD2), u₁.1 ∈ Metric.closedBall p.1.1.1 ρ_p → ‖(w₁ : Euc 2)‖ < ε_p →
          D.framing (u₁, w₁) ∈ (chartAt Euc4 (D.core p.1.1)).source ∧
          chartAt Euc4 (D.core p.1.1) (D.framing (u₁, w₁)) ∈ Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) R_p) ∧
        (∀ (u₂ w₂ : ClosedD2), u₂.1 ∈ Metric.closedBall p.1.2.1 ρ_p → ‖(w₂ : Euc 2)‖ < ε_p →
          D.framing (u₂, w₂) ∈ (chartAt Euc4 (D.core p.1.1)).source ∧
          chartAt Euc4 (D.core p.1.1) (D.framing (u₂, w₂)) ∈ Metric.closedBall (chartAt Euc4 (D.core p.1.1) (D.core p.1.1)) R_p) ∧
        (∀ (w₁ w₂ : ClosedD2), ‖(w₁ : Euc 2)‖ < ε_p → ‖(w₂ : Euc 2)‖ < ε_p →
          ∃ (u₁ u₂ : ClosedD2),
            u₁.1 ∈ Metric.ball p.1.1.1 ρ_p ∧ u₂.1 ∈ Metric.ball p.1.2.1 ρ_p ∧
            D.framing (u₁, w₁) = D.framing (u₂, w₂) ∧
            manifoldTransverseSign4D orient
              (fun x => D.extMap (euc2ProdToEuc4 (x, w₁.1)))
              (fun y => D.extMap (euc2ProdToEuc4 (y, w₂.1))) u₁.1 u₂.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 ∧
            ∀ (v₁ v₂ : ClosedD2),
              v₁.1 ∈ Metric.closedBall p.1.1.1 ρ_p → v₂.1 ∈ Metric.closedBall p.1.2.1 ρ_p →
              D.framing (v₁, w₁) = D.framing (v₂, w₂) → v₁ = u₁ ∧ v₂ = u₂) := by
    intro p
    let m₀ := D.core p.1.1
    let e := chartAt Euc4 m₀
    obtain ⟨R_p, hRp_pos, hRp_tgt, hRp_obs, hRp_sm⟩ :=
      swarmV5Seal_exists_small_convex_chartBall hr_cont hObs (hHit_obs p.1.1 p.1.2 p.2.1 p.2.2)
    have hEq_euc : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = D.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      simpa [handleToEuc4] using (D.extMap_eq (p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (p.2.2.trans (D.extMap_eq (p.1.2, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hsgn_ne : manifoldTransverseSign4D orient
        (fun u => D.extMap (euc2ProdToEuc4 (u, 0)))
        (fun v => D.extMap (euc2ProdToEuc4 (v, 0))) p.1.1.1 p.1.2.1 ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_euc).mpr (hHit_tr p.1.1 p.1.2 p.2.1)
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
        D.contMDiff_extMap D.contMDiff_extMap hEq_euc hsgn_ne
    let W_ch : Set M := e.source ∩ e ⁻¹' Metric.ball (e m₀) R_p
    have hWch_open : IsOpen W_ch := by
      rw [Metric.isOpen_iff]
      intro x ⟨hxS, hxB⟩
      exact Metric.mem_nhds_iff.mp (Filter.inter_mem (e.open_source.mem_nhds hxS)
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hxS)).preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds hxB)))
    have hm₀_W : m₀ ∈ W_ch := ⟨mem_chart_source Euc4 m₀, Metric.mem_ball_self hRp_pos⟩
    have h1_nhds : (fun q : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 q)) ⁻¹' W_ch ∈ 𝓝 (p.1.1.1, (0 : Euc 2)) :=
      (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous).continuousAt.preimage_mem_nhds
        (hWch_open.mem_nhds (by
          change D.extMap (handleToEuc4 (p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ W_ch
          rw [D.extMap_eq]; exact hm₀_W))
    have h2_nhds : (fun q : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 q)) ⁻¹' W_ch ∈ 𝓝 (p.1.2.1, (0 : Euc 2)) :=
      (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous).continuousAt.preimage_mem_nhds
        (hWch_open.mem_nhds (by
          change D.extMap (handleToEuc4 (p.1.2, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ W_ch
          rw [D.extMap_eq]; change D.core p.1.2 ∈ W_ch; rw [← p.2.2]; exact hm₀_W))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp h1_nhds
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp h2_nhds
    have hint := hHit_int p.1.1 p.1.2 p.2.1 p.2.2
    let ρ_p : ℝ := min (min ρ_st (min ((r₀ - ‖(p.1.1 : Euc 2)‖) / 2) ((r₀ - ‖(p.1.2 : Euc 2)‖) / 2)))
      (min (δ₁ / 2) (δ₂ / 2))
    have hρp_pos : 0 < ρ_p :=
      lt_min (lt_min hρ_st (lt_min (by linarith [hint.1]) (by linarith [hint.2])))
        (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
    have hρp_le_st : ρ_p ≤ ρ_st := (min_le_left _ _).trans (min_le_left _ _)
    have hρp_r1 : ‖(p.1.1 : Euc 2)‖ + ρ_p < r₀ := by
      have : ρ_p ≤ (r₀ - ‖(p.1.1 : Euc 2)‖) / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hint.1]
    have hρp_r2 : ‖(p.1.2 : Euc 2)‖ + ρ_p < r₀ := by
      have : ρ_p ≤ (r₀ - ‖(p.1.2 : Euc 2)‖) / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hint.2]
    have hρp_δ1 : ρ_p < δ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
    have hρp_δ2 : ρ_p < δ₂ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₂_pos)
    let K_ann : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \
        (Metric.ball p.1.1.1 ρ_p ×ˢ Metric.ball p.1.2.1 ρ_p)
    have hKann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hKann_ne : ∀ z ∈ K_ann, D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨q, _, _, _, _, hq_uniq⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hz_eq : z = (p.1.1.1, p.1.2.1) :=
        (hq_uniq z hz.1.1 hz.1.2 hEqz).trans
          (hq_uniq (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq_euc).symm
      exact hz.2 (hz_eq ▸ ⟨Metric.mem_ball_self hρp_pos, Metric.mem_ball_self hρp_pos⟩)
    obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmV5Seal_compact_compl_disj_c0
      (F₁ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (F₂ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      hKann_cpt hKann_ne
    let ε_p : ℝ := min (min ε_st ε_ann) (min δ₁ δ₂)
    have hεp_pos : 0 < ε_p := lt_min (lt_min hε_st hε_ann_pos) (lt_min hδ₁_pos hδ₂_pos)
    refine ⟨ρ_p, ε_p, R_p, hρp_pos, hεp_pos, hRp_pos, hρp_r1, hρp_r2, hRp_tgt, hRp_obs, hRp_sm,
      ?_, ?_, ?_⟩
    · intro u₁ w₁ hu₁ hw₁
      have hm : (u₁.1, w₁.1) ∈ Metric.ball (p.1.1.1, (0 : Euc 2)) δ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
        exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hu₁) hρp_δ1)
          (lt_of_lt_of_le hw₁ ((min_le_right _ _).trans (min_le_left _ _)))
      have hw := hδ₁_sub hm
      rw [← D.extMap_eq (u₁, w₁)]
      exact ⟨hw.1, Metric.ball_subset_closedBall hw.2⟩
    · intro u₂ w₂ hu₂ hw₂
      have hm : (u₂.1, w₂.1) ∈ Metric.ball (p.1.2.1, (0 : Euc 2)) δ₂ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
        exact max_lt (lt_of_le_of_lt (Metric.mem_closedBall.mp hu₂) hρp_δ2)
          (lt_of_lt_of_le hw₂ ((min_le_right _ _).trans (min_le_right _ _)))
      have hw := hδ₂_sub hm
      rw [← D.extMap_eq (u₂, w₂)]
      exact ⟨hw.1, Metric.ball_subset_closedBall hw.2⟩
    · intro w₁ w₂ hw₁ hw₂
      have hw₁_st : ‖(w₁ : Euc 2)‖ < ε_st := lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_left _ _))
      have hw₂_st : ‖(w₂ : Euc 2)‖ < ε_st := lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_left _ _))
      have hw₁_ann : ‖(w₁ : Euc 2)‖ < ε_ann := lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_right _ _))
      have hw₂_ann : ‖(w₂ : Euc 2)‖ < ε_ann := lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨q, hq1_st, hq2_st, hq_eq, hq_sgn, hq_uniq⟩ :=
        hstab (fun _ => w₁.1) (fun _ => w₂.1) contDiff_const contDiff_const
          (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hw₁_st, hε_st⟩)
          (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hw₂_st, hε_st⟩)
      have hq_in_p : q.1 ∈ Metric.ball p.1.1.1 ρ_p ∧ q.2 ∈ Metric.ball p.1.2.1 ρ_p := by
        by_contra hnot
        exact hε_ann_spec q ⟨⟨Metric.ball_subset_closedBall hq1_st, Metric.ball_subset_closedBall hq2_st⟩, hnot⟩
          w₁.1 w₂.1 hw₁_ann hw₂_ann hq_eq
      have hq1_cl : q.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have htri : ‖q.1‖ ≤ ‖q.1 - p.1.1.1‖ + ‖p.1.1.1‖ := by
          have := norm_add_le (q.1 - p.1.1.1) p.1.1.1; simpa using this
        have hlt : ‖q.1 - p.1.1.1‖ < ρ_p := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in_p.1
        linarith [hρp_r1, hr₀_le])
      have hq2_cl : q.2 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        have htri : ‖q.2‖ ≤ ‖q.2 - p.1.2.1‖ + ‖p.1.2.1‖ := by
          have := norm_add_le (q.2 - p.1.2.1) p.1.2.1; simpa using this
        have hlt : ‖q.2 - p.1.2.1‖ < ρ_p := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in_p.2
        linarith [hρp_r2, hr₀_le])
      let u₁ : ClosedD2 := ⟨q.1, hq1_cl⟩
      let u₂ : ClosedD2 := ⟨q.2, hq2_cl⟩
      refine ⟨u₁, u₂, hq_in_p.1, hq_in_p.2, ?_, hq_sgn, fun v₁ v₂ hv₁ hv₂ hvEq => ?_⟩
      · rw [← D.extMap_eq (u₁, w₁), ← D.extMap_eq (u₂, w₂)]; exact hq_eq
      · have hvEq' : D.extMap (euc2ProdToEuc4 (v₁.1, w₁.1)) = D.extMap (euc2ProdToEuc4 (v₂.1, w₂.1)) := by
          simpa [handleToEuc4] using (D.extMap_eq (v₁, w₁)).trans (hvEq.trans (D.extMap_eq (v₂, w₂)).symm)
        have hq' := hq_uniq (v₁.1, v₂.1) (Metric.closedBall_subset_closedBall hρp_le_st hv₁)
          (Metric.closedBall_subset_closedBall hρp_le_st hv₂) hvEq'
        exact ⟨Subtype.ext (congrArg Prod.fst hq'), Subtype.ext (congrArg Prod.snd hq')⟩
  choose ρ_p ε_p R_p hρp_pos hεp_pos hRp_pos hρp_r1 hρp_r2 hRp_tgt hRp_obs hRp_sm hch1 hch2 hloc_st using hper
  let sepFn : S_self × S_self → ℝ := fun q => if q.1 = q.2 then 1 else dist q.1.1 q.2.1 / 3
  have hsep_pos : ∀ q : S_self × S_self, 0 < sepFn q := fun q => by
    dsimp only [sepFn]; split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr fun h1 => h (Subtype.ext h1)) (by norm_num)
  have hfold_min : ∀ {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ), 0 < c → (∀ a, 0 < f a) →
      ∃ m : ℝ, 0 < m ∧ m ≤ c ∧ ∀ a, m ≤ f a := by
    intro α _ c f hc hf
    have hgen : ∀ s : Finset α, 0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ a ∈ s, s.fold min c f ≤ f a := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact ⟨hc, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | cons a s ha ih =>
        rw [Finset.fold_cons]
        refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb => ?_⟩
        rcases Finset.mem_cons.mp hb with rfl | hbs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih.2.2 b hbs)
    obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
    exact ⟨Finset.univ.fold min c f, h1, h2, fun a => h3 a (Finset.mem_univ a)⟩
  obtain ⟨r_sep, hr_sep_pos, _, hr_sep_le⟩ :=
    hfold_min (α := S_self × S_self) (δ_diag / 3) sepFn (by positivity) hsep_pos
  obtain ⟨r_box, hr_box_pos, hr_box_le_sep, hr_box_le_ρ⟩ := hfold_min (min r_sep (δ_diag / 3)) ρ_p
    (lt_min hr_sep_pos (by positivity)) hρp_pos
  have hr_box_le_diag : r_box ≤ δ_diag / 3 := hr_box_le_sep.trans (min_le_right _ _)
  let r_in : ℝ := min (r_box / 256) (1 / 256)
  have hr_in_pos : 0 < r_in := lt_min (by positivity) (by norm_num)
  have hr_in_le_box256 : r_in ≤ r_box / 256 := min_le_left _ _
  have hr_in_le_256 : r_in ≤ 1 / 256 := min_le_right _ _
  have hann_box : ∀ p : S_self, ∃ ε_b : ℝ, 0 < ε_b ∧
      ∀ (u₁ u₂ w₁ w₂ : ClosedD2),
        u₁.1 ∈ Metric.closedBall p.1.1.1 (ρ_p p) → u₂.1 ∈ Metric.closedBall p.1.2.1 (ρ_p p) →
        ¬ (u₁.1 ∈ Metric.ball p.1.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.1.2.1 r_in) →
        ‖(w₁ : Euc 2)‖ < ε_b → ‖(w₂ : Euc 2)‖ < ε_b →
        D.framing (u₁, w₁) ≠ D.framing (u₂, w₂) := fun p => by
    let K_b : Set (ClosedD2 × ClosedD2) :=
      ({u : ClosedD2 | u.1 ∈ Metric.closedBall p.1.1.1 (ρ_p p)} ×ˢ
        {v : ClosedD2 | v.1 ∈ Metric.closedBall p.1.2.1 (ρ_p p)}) \
      ({u : ClosedD2 | u.1 ∈ Metric.ball p.1.1.1 r_in} ×ˢ
        {v : ClosedD2 | v.1 ∈ Metric.ball p.1.2.1 r_in})
    have hKb_cpt : IsCompact K_b :=
      ((Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact.prod
        (Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact).diff
        ((Metric.isOpen_ball.preimage continuous_subtype_val).prod
          (Metric.isOpen_ball.preimage continuous_subtype_val))
    have hKb_ne : ∀ z ∈ K_b,
        D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
      intro z hz hEqz
      have hEqc : D.framing (z.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
          D.framing (z.2, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← D.extMap_eq, ← D.extMap_eq]; exact hEqz
      obtain ⟨u₁₀, u₂₀, _, _, _, _, huniq0⟩ := hloc_st p ⟨0, mem_closedBall_self zero_le_one⟩
        ⟨0, mem_closedBall_self zero_le_one⟩ (by simpa using hεp_pos p) (by simpa using hεp_pos p)
      have hzp := huniq0 z.1 z.2 hz.1.1 hz.1.2 hEqc
      have hpp := huniq0 p.1.1 p.1.2 (mem_closedBall_self (hρp_pos p).le) (mem_closedBall_self (hρp_pos p).le) p.2.2
      exact hz.2 ⟨by rw [hzp.1.trans hpp.1.symm]; exact Metric.mem_ball_self hr_in_pos,
                  by rw [hzp.2.trans hpp.2.symm]; exact Metric.mem_ball_self hr_in_pos⟩
    obtain ⟨ε_b, hεb_pos, hεb_spec⟩ := swarmV5Seal_compact_compl_disj_c0
      (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hKb_cpt hKb_ne
    refine ⟨ε_b, hεb_pos, fun u₁ u₂ w₁ w₂ h1 h2 hnot hw₁ hw₂ hEq => ?_⟩
    exact hεb_spec (u₁, u₂) ⟨⟨h1, h2⟩, hnot⟩ w₁.1 w₂.1 hw₁ hw₂
      (by change D.extMap (handleToEuc4 (u₁, w₁)) = D.extMap (handleToEuc4 (u₂, w₂)); rw [D.extMap_eq (u₁, w₁), D.extMap_eq (u₂, w₂)]; exact hEq)
  choose ε_box hεbox_pos hεbox_spec using hann_box
  let Dom : Set (ClosedD2 × ClosedD2) :=
    {z : ClosedD2 × ClosedD2 | ‖(z.1 : Euc 2)‖ ≤ r₀ ∧ ‖(z.2 : Euc 2)‖ ≤ r₀ ∧ δ_diag ≤ dist z.1.1 z.2.1}
  have hDom_cpt : IsCompact Dom :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).inter
        (isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).dist
          (continuous_subtype_val.comp continuous_snd))))).isCompact
  let U_boxes : Set (ClosedD2 × ClosedD2) :=
    ⋃ p : S_self, {u : ClosedD2 | u.1 ∈ Metric.ball p.1.1.1 r_in} ×ˢ
                  {v : ClosedD2 | v.1 ∈ Metric.ball p.1.2.1 r_in}
  have hUboxes_open : IsOpen U_boxes := isOpen_iUnion fun p =>
    (Metric.isOpen_ball.preimage continuous_subtype_val).prod
      (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hRest_ne : ∀ z ∈ Dom \ U_boxes,
      D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEqz
    change D.extMap (handleToEuc4 (z.1, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      D.extMap (handleToEuc4 (z.2, ⟨0, mem_closedBall_self zero_le_one⟩)) at hEqz
    rw [D.extMap_eq (z.1, ⟨0, mem_closedBall_self zero_le_one⟩),
        D.extMap_eq (z.2, ⟨0, mem_closedBall_self zero_le_one⟩)] at hEqz
    have hne : z.1 ≠ z.2 := fun h => by
      have := hz.1.2.2; rw [h, dist_self] at this; linarith
    exact hz.2 (Set.mem_iUnion.mpr ⟨⟨z, hne, hEqz⟩, Metric.mem_ball_self hr_in_pos, Metric.mem_ball_self hr_in_pos⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := swarmV5Seal_compact_compl_disj_c0
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (hDom_cpt.diff hUboxes_open) hRest_ne
  obtain ⟨δ_off, hδ_off_pos, hδ_off_le_min, hδ_off_le_both⟩ :=
    hfold_min (min (min (1 / 4 : ℝ) δ_diag) ε_rest) (fun p => min (ε_p p) (ε_box p))
      (lt_min (lt_min (by norm_num) hδd_pos) hε_rest_pos) (fun p => lt_min (hεp_pos p) (hεbox_pos p))
  have hδ_le_14 : δ_off ≤ 1 / 4 := (hδ_off_le_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_diag : δ_off ≤ δ_diag := (hδ_off_le_min.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_rest : δ_off ≤ ε_rest := hδ_off_le_min.trans (min_le_right _ _)
  have hδ_off_le_ε : ∀ p, δ_off ≤ ε_p p := fun p => (hδ_off_le_both p).trans (min_le_left _ _)
  have hδ_off_le_box : ∀ p, δ_off ≤ ε_box p := fun p => (hδ_off_le_both p).trans (min_le_right _ _)
  refine ⟨r_box, r_in, δ_off, hr_box_pos, hr_in_pos, hr_in_le_box256, hr_in_le_256,
    hδ_off_pos, hδ_le_14, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hle := hr_box_le_ρ ⟨p, hp⟩
    refine ⟨by linarith [hρp_r1 ⟨p, hp⟩], by linarith [hρp_r2 ⟨p, hp⟩], ?_⟩
    rw [Set.disjoint_left]
    intro a ha1 ha2
    have htri := dist_triangle p.1.1 a p.2.1
    rw [dist_comm p.1.1 a] at htri
    linarith [hS_sep_diag ⟨p, hp⟩, Metric.mem_closedBall.mp ha1, Metric.mem_closedBall.mp ha2]
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha1, hb1⟩ ⟨ha2, hb2⟩
    have hsep : r_box ≤ dist p₁ p₂ / 3 := by
      have h1 := hr_sep_le (⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩)
      have hneq : (⟨p₁, hp₁⟩ : S_self) ≠ ⟨p₂, hp₂⟩ := fun h => hne (congrArg Subtype.val h)
      simp only [sepFn, hneq, ↓reduceIte] at h1
      exact (hr_box_le_sep.trans (min_le_left _ _)).trans h1
    have hd1 : dist p₁.1.1 p₂.1.1 ≤ 2 * r_box := by
      have htri := dist_triangle p₁.1.1 a p₂.1.1
      rw [dist_comm p₁.1.1 a] at htri
      linarith [Metric.mem_closedBall.mp ha1, Metric.mem_closedBall.mp ha2]
    have hd2 : dist p₁.2.1 p₂.2.1 ≤ 2 * r_box := by
      have htri := dist_triangle p₁.2.1 b p₂.2.1
      rw [dist_comm p₁.2.1 b] at htri
      linarith [Metric.mem_closedBall.mp hb1, Metric.mem_closedBall.mp hb2]
    have hdp : dist p₁ p₂ ≤ 2 * r_box := by
      rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
      exact max_le hd1 hd2
    linarith
  · intro w₁ w₂ hw₁ hw₂
    constructor
    · intro u₁ u₂ hu₁ hu₂ hne hEq
      have hge : δ_diag ≤ dist u₁.1 u₂.1 := by
        by_contra hlt; push Not at hlt
        have hp := hδd_inj u₁ u₂ w₁ w₂ hlt (lt_of_lt_of_le hw₁ hδ_le_diag) (lt_of_lt_of_le hw₂ hδ_le_diag) hEq
        rcases hne with h | h <;> [exact h hp.1; exact h hp.2]
      by_contra hnone; push Not at hnone
      have hnotU : (u₁, u₂) ∉ U_boxes := by
        intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨p, h1, h2⟩
        exact hnone p.1 p.2 h1 h2
      exact hε_rest_spec (u₁, u₂) ⟨⟨hu₁, hu₂, hge⟩, hnotU⟩ w₁.1 w₂.1
        (lt_of_lt_of_le hw₁ hδ_le_rest) (lt_of_lt_of_le hw₂ hδ_le_rest)
        (by change D.extMap (handleToEuc4 (u₁, w₁)) = D.extMap (handleToEuc4 (u₂, w₂)); rw [D.extMap_eq (u₁, w₁), D.extMap_eq (u₂, w₂)]; exact hEq)
    · intro p hp
      obtain ⟨u₁, u₂, hu₁_ρ, hu₂_ρ, hEq, hsgn, huniq⟩ := hloc_st ⟨p, hp⟩ w₁ w₂
        (lt_of_lt_of_le hw₁ (hδ_off_le_ε ⟨p, hp⟩)) (lt_of_lt_of_le hw₂ (hδ_off_le_ε ⟨p, hp⟩))
      have hin : u₁.1 ∈ Metric.ball p.1.1 r_in ∧ u₂.1 ∈ Metric.ball p.2.1 r_in := by
        by_contra hnot
        exact hεbox_spec ⟨p, hp⟩ u₁ u₂ w₁ w₂
          (Metric.ball_subset_closedBall hu₁_ρ) (Metric.ball_subset_closedBall hu₂_ρ) hnot
          (lt_of_lt_of_le hw₁ (hδ_off_le_box ⟨p, hp⟩))
          (lt_of_lt_of_le hw₂ (hδ_off_le_box ⟨p, hp⟩)) hEq
      have hu_ne : u₁ ≠ u₂ := fun h => by
        have htri := dist_triangle p.1.1 u₁.1 p.2.1
        rw [dist_comm p.1.1 u₁.1] at htri
        have h1 : dist u₁.1 p.1.1 < r_in := Metric.mem_ball.mp hin.1
        have h2 : dist u₁.1 p.2.1 < r_in := by rw [h]; exact Metric.mem_ball.mp hin.2
        linarith [hS_sep_diag ⟨p, hp⟩, hr_in_le_box256, hr_box_le_diag]
      refine ⟨u₁, u₂, hin.1, hin.2, hu_ne, hEq, hsgn, fun v₁ v₂ hv₁ hv₂ hvEq => ?_⟩
      exact huniq v₁ v₂ (Metric.closedBall_subset_closedBall (hr_box_le_ρ ⟨p, hp⟩) hv₁)
        (Metric.closedBall_subset_closedBall (hr_box_le_ρ ⟨p, hp⟩) hv₂) hvEq
  · intro p hp w₁p w₁m w₂ hw₁p hw₁m hw₂ u₁p u₁m u₂ hu₁p hu₁m hu₂ hEqp hEqm
    let e := chartAt Euc4 (D.core p.1)
    have hle := hr_box_le_ρ ⟨p, hp⟩
    have hεle := hδ_off_le_ε ⟨p, hp⟩
    let γ₁ : C(Set.Icc (0 : ℝ) 1, M) :=
      D.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w₁p w₁m))
    let γ₂ : C(Set.Icc (0 : ℝ) 1, M) :=
      D.framing.comp (u₂.prodMk (ContinuousMap.const _ w₂))
    have hγ₁_in : ∀ t : Set.Icc (0 : ℝ) 1, γ₁ t ∈ e.source ∧
        e (γ₁ t) ∈ Metric.closedBall (e (D.core p.1)) (R_p ⟨p, hp⟩) := fun t => by
      have hu : (closedD2SegPath u₁p u₁m t).1 ∈ Metric.closedBall p.1.1 (ρ_p ⟨p, hp⟩) :=
        Metric.closedBall_subset_closedBall hle <|
          (convex_closedBall p.1.1 r_box) hu₁p hu₁m (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)
      have hw : ‖((closedD2SegPath w₁p w₁m t) : Euc 2)‖ < ε_p ⟨p, hp⟩ := by
        have h1 : ‖(w₁p : Euc 2)‖ < ε_p ⟨p, hp⟩ := lt_of_lt_of_le hw₁p hεle
        have h2 : ‖(w₁m : Euc 2)‖ < ε_p ⟨p, hp⟩ := lt_of_lt_of_le hw₁m hεle
        change ‖(1 - t.1) • (w₁p : Euc 2) + t.1 • (w₁m : Euc 2)‖ < ε_p ⟨p, hp⟩
        have htri := norm_add_le ((1 - t.1) • (w₁p : Euc 2)) (t.1 • (w₁m : Euc 2))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1] at htri
        by_cases ht0 : t.1 = 0
        · simp only [ht0, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at htri ⊢
          linarith
        · have ht_pos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have ha : (1 - t.1) * ‖(w₁p : Euc 2)‖ ≤ (1 - t.1) * ε_p ⟨p, hp⟩ :=
            mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr t.2.2)
          have hb : t.1 * ‖(w₁m : Euc 2)‖ < t.1 * ε_p ⟨p, hp⟩ := mul_lt_mul_of_pos_left h2 ht_pos
          linarith
      exact hch1 ⟨p, hp⟩ _ _ hu hw
    have hγ₂_in : ∀ t : Set.Icc (0 : ℝ) 1, γ₂ t ∈ e.source ∧
        e (γ₂ t) ∈ Metric.closedBall (e (D.core p.1)) (R_p ⟨p, hp⟩) := fun t =>
      hch2 ⟨p, hp⟩ (u₂ t) w₂ (Metric.closedBall_subset_closedBall hle (hu₂ t)) (lt_of_lt_of_le hw₂ hεle)
    let α₁ : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => e (γ₁ t), e.continuousOn.comp_continuous γ₁.continuous fun t => (hγ₁_in t).1⟩
    let α₂ : C(Set.Icc (0 : ℝ) 1, Euc4) :=
      ⟨fun t => e (γ₂ t), e.continuousOn.comp_continuous γ₂.continuous fun t => (hγ₂_in t).1⟩
    have hH_euc_mem : ∀ q : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        (1 - q.1.1) • α₁ q.2 + q.1.1 • α₂ q.2 ∈ Metric.closedBall (e (D.core p.1)) (R_p ⟨p, hp⟩) := fun q =>
      (convex_closedBall (e (D.core p.1)) (R_p ⟨p, hp⟩)) (hγ₁_in q.2).2 (hγ₂_in q.2).2
        (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 q.1.1)
    let H_map : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M) :=
      ⟨fun q => e.symm ((1 - q.1.1) • α₁ q.2 + q.1.1 • α₂ q.2),
        e.continuousOn_symm.comp_continuous
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (α₁.continuous.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (α₂.continuous.comp continuous_snd)))
          fun q => hRp_tgt ⟨p, hp⟩ (hH_euc_mem q)⟩
    have hEnd0 : γ₁ swarmUnitI0 = γ₂ swarmUnitI0 := by
      change D.framing (closedD2SegPath u₁p u₁m swarmUnitI0, closedD2SegPath w₁p w₁m swarmUnitI0) =
        D.framing (u₂ swarmUnitI0, w₂)
      rw [closedD2SegPath_zero, closedD2SegPath_zero]; exact hEqp
    have hEnd1 : γ₁ swarmUnitI1 = γ₂ swarmUnitI1 := by
      change D.framing (closedD2SegPath u₁p u₁m swarmUnitI1, closedD2SegPath w₁p w₁m swarmUnitI1) =
        D.framing (u₂ swarmUnitI1, w₂)
      rw [closedD2SegPath_one, closedD2SegPath_one]; exact hEqm
    let H : SwarmW09BSegHomotopy M γ₁ γ₂ := {
      toContinuousMap := H_map
      top_eq := fun t => by
        change e.symm ((1 - (0 : ℝ)) • e (γ₁ t) + (0 : ℝ) • e (γ₂ t)) = γ₁ t
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact e.left_inv (hγ₁_in t).1
      bot_eq := fun t => by
        change e.symm ((1 - (1 : ℝ)) • e (γ₁ t) + (1 : ℝ) • e (γ₂ t)) = γ₂ t
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact e.left_inv (hγ₂_in t).1
      left_eq := fun s => by
        change e.symm ((1 - s.1) • e (γ₁ swarmUnitI0) + s.1 • e (γ₂ swarmUnitI0)) = γ₁ swarmUnitI0
        rw [← hEnd0, ← add_smul, sub_add_cancel, one_smul]
        exact e.left_inv (hγ₁_in swarmUnitI0).1
      right_eq := fun s => by
        change e.symm ((1 - s.1) • e (γ₁ swarmUnitI1) + s.1 • e (γ₂ swarmUnitI1)) = γ₁ swarmUnitI1
        rw [← hEnd1, ← add_smul, sub_add_cancel, one_smul]
        exact e.left_inv (hγ₁_in swarmUnitI1).1 }
    have hH_sub : Set.range H.toContinuousMap ⊆
        e.symm '' Metric.closedBall (e (D.core p.1)) (R_p ⟨p, hp⟩) := by
      rintro _ ⟨q, rfl⟩; exact ⟨_, hH_euc_mem q, rfl⟩
    exact ⟨H, (hRp_obs ⟨p, hp⟩).mono_left hH_sub, (hRp_sm ⟨p, hp⟩).mono hH_sub⟩

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology M] in
/-- **Global Model-Zone Injectivity of `S.sphere.framing`**:
for ANY `S : SwarmW13SymContractionSphere C M_A M_B ε η_M` (`4 * C.scale < C.radius`, `0 < ε ≤ 1/4`),
there exists `0 < δ_emb ≤ 1/4` such that `S.sphere.framing` is globally injective on
`{q : SphereS2 | 1/128 < symRadSqB q.1 ∧ 1/128 < symRadSqA q.1} × {w : ClosedD2 | ‖w‖ < δ_emb}`! -/
theorem swarmV5Seal_symSphere_model_injOn
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K} {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B}
    {ε η_M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) :
    ∃ δ_emb : ℝ, 0 < δ_emb ∧ δ_emb ≤ 1 / 4 ∧
      ∀ (q₁ q₂ : SphereS2) (w₁ w₂ : ClosedD2),
        1 / 128 < symRadSqB q₁.1 → 1 / 128 < symRadSqA q₁.1 →
        1 / 128 < symRadSqB q₂.1 → 1 / 128 < symRadSqA q₂.1 →
        ‖(w₁ : Euc 2)‖ < δ_emb → ‖(w₂ : Euc 2)‖ < δ_emb →
        S.sphere.framing (q₁, w₁) = S.sphere.framing (q₂, w₂) → q₁ = q₂ ∧ w₁ = w₂ := by
  classical
  -- Step 1: On `{1/128 ≤ symRadSqB ∧ 1/128 ≤ symRadSqA}`, `S.sphere.core q = C.scaledEmbed (symCore ε q.1)`
  have hcore_cl : ∀ q : SphereS2, 1 / 128 ≤ symRadSqB q.1 → 1 / 128 ≤ symRadSqA q.1 →
      S.sphere.core q = C.scaledEmbed (symCore ε q.1) := by
    intro q hB hA
    have hcont_S : Continuous (fun u : SphereS2 => S.sphere.core u) := S.sphere.core.continuous
    have hcont_C : Continuous (fun u : SphereS2 => C.scaledEmbed (symCore ε u.1)) := by
      have hsc_in : ∀ u : SphereS2, symCore ε u.1 ∈ Metric.ball (0 : Euc4) 2 :=
        fun u => symCore_mem_ball2 hε0 hε1 u
      have hmap : (fun u : SphereS2 => C.scaledEmbed (symCore ε u.1)) =
          fun u => C.e.symm (C.center + C.scale • symCore ε u.1) := rfl
      rw [hmap]
      refine C.e.continuousOn_symm.comp_continuous
        (continuous_const.add (((contDiff_symCore ε).continuous.comp continuous_subtype_val).const_smul C.scale))
        fun u => C.closedBall_subset_target (Metric.mem_closedBall.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
          have h2 : ‖symCore ε u.1‖ < 2 := by simpa [Metric.mem_ball] using hsc_in u
          nlinarith [C.scale_pos]))
    by_cases hBs : 1 / 128 < symRadSqB q.1
    · by_cases hAs : 1 / 128 < symRadSqA q.1
      · change S.sphere.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [S.model_agree q _ hBs hAs, symModel_zero]
      · have hAeq : symRadSqA q.1 = 1 / 128 := le_antisymm (not_lt.mp hAs) hA
        have ⟨hy_gt, haxA, hradA⟩ := sphereS2_of_symRadSqA_le (hAeq.le.trans (by norm_num))
        have hsq_xz : q.1 0 ^ 2 + q.1 2 ^ 2 = 1 / 128 := by linarith
        let sgn : ℝ := if 0 ≤ q.1 1 then 1 else -1
        have hq1_eq : q.1 1 = sgn * Real.sqrt (1 - 1 / 128) := by
          have hsq := sphereS2_coord_sq_sum q
          have hy2 : q.1 1 ^ 2 = 1 - 1 / 128 := by linarith
          dsimp only [sgn]; split_ifs with h0
          · rw [one_mul, ← hy2, Real.sqrt_sq h0]
          · push Not at h0
            rw [neg_one_mul, ← hy2, Real.sqrt_sq_eq_abs, abs_of_neg h0, neg_neg]
        have ht_bds : ∀ n : ℕ, 1 < (1 : ℝ) + 1 / ((n : ℝ) + 10) ∧ (1 : ℝ) + 1 / ((n : ℝ) + 10) ≤ 11 / 10 := fun n => by
          have hn10 : (10 : ℝ) ≤ (n : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 10) := by positivity
          have hdiv_le : 1 / ((n : ℝ) + 10) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hn10
          exact ⟨by linarith, by linarith⟩
        let seq : ℕ → SphereS2 := fun n =>
          let t : ℝ := 1 + 1 / ((n : ℝ) + 10)
          ⟨WithLp.toLp 2 ![t * q.1 0, sgn * Real.sqrt (1 - t ^ 2 / 128), t * q.1 2], by
            have ht1 := (ht_bds n).1
            have ht2 := (ht_bds n).2
            have hrad : 0 ≤ 1 - t ^ 2 / 128 := by nlinarith
            rw [mem_sphere_zero_iff_norm]
            have hnsq : ‖(WithLp.toLp 2 ![t * q.1 0, sgn * Real.sqrt (1 - t ^ 2 / 128), t * q.1 2] : Euc 3)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              have hs2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
              simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hrad, hs2, one_mul]
              nlinarith [hsq_xz]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![t * q.1 0, sgn * Real.sqrt (1 - t ^ 2 / 128), t * q.1 2] : Euc 3)]⟩
        have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 q) := by
          rw [tendsto_subtype_rng]
          have ht_ten : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 10)) Filter.atTop (𝓝 1) := by
            have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 10)) Filter.atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop)
            simpa using tendsto_const_nhds.add h0
          have hpi : Filter.Tendsto (fun n : ℕ => fun i : Fin 3 => (seq n).1 i) Filter.atTop (𝓝 fun i : Fin 3 => q.1 i) := by
            rw [tendsto_pi_nhds]; intro i; fin_cases i
            · simpa [seq] using ht_ten.mul_const (q.1 0)
            · have hsub : Filter.Tendsto (fun n : ℕ => 1 - (1 + 1 / ((n : ℝ) + 10)) ^ 2 / 128) Filter.atTop (𝓝 (1 - 1 / 128)) := by
                simpa using tendsto_const_nhds.sub ((ht_ten.pow 2).div_const 128)
              simpa [seq, hq1_eq] using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hsub)
            · simpa [seq] using ht_ten.mul_const (q.1 2)
          exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hpi
        have hseq_eq : ∀ n : ℕ, S.sphere.core (seq n) = C.scaledEmbed (symCore ε (seq n).1) := fun n => by
          set t : ℝ := 1 + 1 / ((n : ℝ) + 10)
          have ht_gt : 1 < t := (ht_bds n).1
          have ht_le : t ≤ 11 / 10 := (ht_bds n).2
          have hrad_ge : 7 / 8 < Real.sqrt (1 - t ^ 2 / 128) := by
            have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - t ^ 2 / 128)) ^ 2 := by
              rw [Real.sq_sqrt (by nlinarith)]; nlinarith
            nlinarith [Real.sqrt_nonneg (1 - t ^ 2 / 128)]
          have hy_ge : 7 / 8 ≤ |(seq n).1 1| := by
            change 7 / 8 ≤ |sgn * Real.sqrt (1 - t ^ 2 / 128)|
            rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 - t ^ 2 / 128))]
            have hs1 : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
            rw [hs1, one_mul]; exact hrad_ge.le
          have hax : symAxisA ((seq n).1 1) = 0 := by unfold symAxisA; rw [symB2_eq_one hy_ge]; ring
          have hrA_eq : symRadSqA (seq n).1 = t ^ 2 / 128 := by
            unfold symRadSqA; rw [hax]
            change (t * q.1 0 - 0) ^ 2 + (t * q.1 2) ^ 2 = t ^ 2 / 128
            nlinarith [hsq_xz]
          have ht2_gt : (1 : ℝ) < t ^ 2 := by nlinarith [ht_gt]
          have ht2_le : t ^ 2 ≤ 4 := by nlinarith [ht_gt, ht_le]
          have hrA_gt : 1 / 128 < symRadSqA (seq n).1 := by rw [hrA_eq]; linarith
          have hrA_le32 : symRadSqA (seq n).1 ≤ 1 / 32 := by rw [hrA_eq]; linarith
          have hrB_gt : 1 / 128 < symRadSqB (seq n).1 := by
            by_contra hle; push Not at hle
            exact symRadSq_disjoint (seq n).1 (hle.trans (by norm_num)) hrA_le32
          change S.sphere.framing (seq n, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [S.model_agree (seq n) _ hrB_gt hrA_gt, symModel_zero]
        exact tendsto_nhds_unique (hcont_S.continuousAt.tendsto.comp hseq_tendsto)
          ((hcont_C.continuousAt.tendsto.comp hseq_tendsto).congr (fun n => (hseq_eq n).symm))
    · have hBeq : symRadSqB q.1 = 1 / 128 := le_antisymm (not_lt.mp hBs) hB
      have ⟨hz_gt, haxB, hradB⟩ := sphereS2_of_symRadSqB_le (hBeq.le.trans (by norm_num))
      have hsq_xy : q.1 0 ^ 2 + q.1 1 ^ 2 = 1 / 128 := by linarith
      let sgn : ℝ := if 0 ≤ q.1 2 then 1 else -1
      have hq2_eq : q.1 2 = sgn * Real.sqrt (1 - 1 / 128) := by
        have hsq := sphereS2_coord_sq_sum q
        have hz2 : q.1 2 ^ 2 = 1 - 1 / 128 := by linarith
        dsimp only [sgn]; split_ifs with h0
        · rw [one_mul, ← hz2, Real.sqrt_sq h0]
        · push Not at h0
          rw [neg_one_mul, ← hz2, Real.sqrt_sq_eq_abs, abs_of_neg h0, neg_neg]
      have ht_bds : ∀ n : ℕ, 1 < (1 : ℝ) + 1 / ((n : ℝ) + 10) ∧ (1 : ℝ) + 1 / ((n : ℝ) + 10) ≤ 11 / 10 := fun n => by
        have hn10 : (10 : ℝ) ≤ (n : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 10) := by positivity
        have hdiv_le : 1 / ((n : ℝ) + 10) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hn10
        exact ⟨by linarith, by linarith⟩
      let seq : ℕ → SphereS2 := fun n =>
        let t : ℝ := 1 + 1 / ((n : ℝ) + 10)
        ⟨WithLp.toLp 2 ![t * q.1 0, t * q.1 1, sgn * Real.sqrt (1 - t ^ 2 / 128)], by
          have ht1 := (ht_bds n).1
          have ht2 := (ht_bds n).2
          have hrad : 0 ≤ 1 - t ^ 2 / 128 := by nlinarith
          rw [mem_sphere_zero_iff_norm]
          have hnsq : ‖(WithLp.toLp 2 ![t * q.1 0, t * q.1 1, sgn * Real.sqrt (1 - t ^ 2 / 128)] : Euc 3)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            have hs2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hrad, hs2, one_mul]
            nlinarith [hsq_xy]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![t * q.1 0, t * q.1 1, sgn * Real.sqrt (1 - t ^ 2 / 128)] : Euc 3)]⟩
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 q) := by
        rw [tendsto_subtype_rng]
        have ht_ten : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 10)) Filter.atTop (𝓝 1) := by
          have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 10)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 10 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.add h0
        have hpi : Filter.Tendsto (fun n : ℕ => fun i : Fin 3 => (seq n).1 i) Filter.atTop (𝓝 fun i : Fin 3 => q.1 i) := by
          rw [tendsto_pi_nhds]; intro i; fin_cases i
          · simpa [seq] using ht_ten.mul_const (q.1 0)
          · simpa [seq] using ht_ten.mul_const (q.1 1)
          · have hsub : Filter.Tendsto (fun n : ℕ => 1 - (1 + 1 / ((n : ℝ) + 10)) ^ 2 / 128) Filter.atTop (𝓝 (1 - 1 / 128)) := by
              simpa using tendsto_const_nhds.sub ((ht_ten.pow 2).div_const 128)
            simpa [seq, hq2_eq] using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hsub)
        exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.continuousAt.tendsto.comp hpi
      have hseq_eq : ∀ n : ℕ, S.sphere.core (seq n) = C.scaledEmbed (symCore ε (seq n).1) := fun n => by
        set t : ℝ := 1 + 1 / ((n : ℝ) + 10)
        have ht_gt : 1 < t := (ht_bds n).1
        have ht_le : t ≤ 11 / 10 := (ht_bds n).2
        have hrad_ge : 7 / 8 < Real.sqrt (1 - t ^ 2 / 128) := by
          have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - t ^ 2 / 128)) ^ 2 := by
            rw [Real.sq_sqrt (by nlinarith)]; nlinarith
          nlinarith [Real.sqrt_nonneg (1 - t ^ 2 / 128)]
        have hz_ge : 7 / 8 ≤ |(seq n).1 2| := by
          change 7 / 8 ≤ |sgn * Real.sqrt (1 - t ^ 2 / 128)|
          rw [abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt (1 - t ^ 2 / 128))]
          have hs1 : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [hs1, one_mul]; exact hrad_ge.le
        have hax : symAxisB ((seq n).1 2) = 0 := by unfold symAxisB; rw [symB2_eq_one hz_ge]; ring
        have hrB_eq : symRadSqB (seq n).1 = t ^ 2 / 128 := by
          unfold symRadSqB; rw [hax]
          change (t * q.1 0 - 0) ^ 2 + (t * q.1 1) ^ 2 = t ^ 2 / 128
          nlinarith [hsq_xy]
        have ht2_gt : (1 : ℝ) < t ^ 2 := by nlinarith [ht_gt]
        have ht2_le : t ^ 2 ≤ 4 := by nlinarith [ht_gt, ht_le]
        have hrB_gt : 1 / 128 < symRadSqB (seq n).1 := by rw [hrB_eq]; linarith
        have hrB_le32 : symRadSqB (seq n).1 ≤ 1 / 32 := by rw [hrB_eq]; linarith
        have hrA_gt : 1 / 128 < symRadSqA (seq n).1 := by
          by_contra hle; push Not at hle
          exact symRadSq_disjoint (seq n).1 hrB_le32 (hle.trans (by norm_num))
        change S.sphere.framing (seq n, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [S.model_agree (seq n) _ hrB_gt hrA_gt, symModel_zero]
      exact tendsto_nhds_unique (hcont_S.continuousAt.tendsto.comp hseq_tendsto)
        ((hcont_C.continuousAt.tendsto.comp hseq_tendsto).congr (fun n => (hseq_eq n).symm))
  -- Step 2: Near-diagonal injectivity + compact off-diagonal separation
  obtain ⟨δ_diag, hδd_pos, hδd_inj⟩ := swarmV5Seal_sphere_framing_diag_inj S.sphere
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K_mod : Set (SphereS2 × SphereS2) :=
    {p | 1 / 128 ≤ symRadSqB p.1.1 ∧ 1 / 128 ≤ symRadSqA p.1.1 ∧
         1 / 128 ≤ symRadSqB p.2.1 ∧ 1 / 128 ≤ symRadSqA p.2.1 ∧
         δ_diag ≤ dist p.1 p.2}
  have hKmod_cpt : IsCompact K_mod :=
    ((isClosed_le continuous_const (contDiff_symRadSqB.continuous.comp (continuous_subtype_val.comp continuous_fst))).inter
      ((isClosed_le continuous_const (contDiff_symRadSqA.continuous.comp (continuous_subtype_val.comp continuous_fst))).inter
        ((isClosed_le continuous_const (contDiff_symRadSqB.continuous.comp (continuous_subtype_val.comp continuous_snd))).inter
          ((isClosed_le continuous_const (contDiff_symRadSqA.continuous.comp (continuous_subtype_val.comp continuous_snd))).inter
            (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))))).isCompact
  have hKmod_ne : ∀ p ∈ K_mod, S.sphere.extMap (p.1.1, 0) ≠ S.sphere.extMap (p.2.1, 0) := by
    intro p hp hEq
    rw [S.sphere.extMap_eq p.1 ⟨0, mem_closedBall_self zero_le_one⟩,
        S.sphere.extMap_eq p.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq
    change S.sphere.core p.1 = S.sphere.core p.2 at hEq
    rw [hcore_cl p.1 hp.1 hp.2.1, hcore_cl p.2 hp.2.2.1 hp.2.2.2.1] at hEq
    have hmem : ∀ u : SphereS2, symCore ε u.1 ∈ Metric.closedBall (0 : Euc4) 4 := fun u =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (symCore_mem_ball2 hε0 hε1 u))
    have hsc_eq : symCore ε p.1.1 = symCore ε p.2.1 :=
      C.scaledEmbed_injOn hR.le (hmem p.1) (hmem p.2) hEq
    have hp_eq : p.1 = p.2 := symCore_injective hε0 hsc_eq
    have := hp.2.2.2.2; rw [hp_eq, dist_self] at this; linarith
  obtain ⟨ε_mod, hεm_pos, hεm_spec⟩ := swarmV5Seal_compact_compl_disj_c0
    (F₁ := fun zv : SphereS2 × Euc 2 => S.sphere.extMap (zv.1.1, zv.2))
    (F₂ := fun zv : SphereS2 × Euc 2 => S.sphere.extMap (zv.1.1, zv.2))
    (S.sphere.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (S.sphere.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hKmod_cpt hKmod_ne
  let δ_emb : ℝ := min (min (1 / 4) δ_diag) ε_mod
  refine ⟨δ_emb, lt_min (lt_min (by norm_num) hδd_pos) hεm_pos,
    (min_le_left _ _).trans (min_le_left _ _),
    fun q₁ q₂ w₁ w₂ hB1 hA1 hB2 hA2 hw₁ hw₂ hEq => ?_⟩
  by_cases hlt : dist q₁ q₂ < δ_diag
  · exact hδd_inj q₁ q₂ w₁ w₂ hlt
      (lt_of_lt_of_le hw₁ ((min_le_left _ _).trans (min_le_right _ _)))
      (lt_of_lt_of_le hw₂ ((min_le_left _ _).trans (min_le_right _ _))) hEq
  · push Not at hlt
    exfalso
    exact hεm_spec (q₁, q₂) ⟨hB1.le, hA1.le, hB2.le, hA2.le, hlt⟩ w₁.1 w₂.1
      (lt_of_lt_of_le hw₁ (min_le_right _ _)) (lt_of_lt_of_le hw₂ (min_le_right _ _))
      (by rw [S.sphere.extMap_eq q₁ w₁, S.sphere.extMap_eq q₂ w₂]; exact hEq)

end TwoDiscConstOffsetStability

/-! ## Section 2: Stereographic Segment Containment, Pushoff Sheet Formulas, & Exact Cap Orientation Signs -/

section StereoSegAndSymPushSheets

/-- Exact chordal-distance identity for inverse stereographic projection `sphereS2HemisphereMinus`. -/
lemma swarmV5Seal_hemiMinus_dist_sq (a b : Euc 2) :
    ‖sphereS2HemisphereMinus a - sphereS2HemisphereMinus b‖ ^ 2 *
        (stereoDenom a * stereoDenom b) =
      4 * ‖a - b‖ ^ 2 := by
  have ha : stereoDenom a ≠ 0 := (stereoDenom_pos a).ne'
  have hb : stereoDenom b ≠ 0 := (stereoDenom_pos b).ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, sphereS2HemisphereMinus, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  field_simp [ha, hb]
  unfold stereoDenom
  ring

/-- `sphereS2HemisphereMinus` is globally `2`-Lipschitz. -/
lemma swarmV5Seal_hemiMinus_lipschitz (a b : Euc 2) :
    ‖sphereS2HemisphereMinus a - sphereS2HemisphereMinus b‖ ≤ 2 * ‖a - b‖ := by
  have ha : 1 ≤ stereoDenom a := by
    unfold stereoDenom; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have hb : 1 ≤ stereoDenom b := by
    unfold stereoDenom; linarith [sq_nonneg (b 0), sq_nonneg (b 1)]
  have hprod : 1 ≤ stereoDenom a * stereoDenom b := by nlinarith
  have hid := swarmV5Seal_hemiMinus_dist_sq a b
  have hsq : ‖sphereS2HemisphereMinus a - sphereS2HemisphereMinus b‖ ^ 2 ≤ (2 * ‖a - b‖) ^ 2 := by
    nlinarith [sq_nonneg ‖sphereS2HemisphereMinus a - sphereS2HemisphereMinus b‖]
  nlinarith [norm_nonneg (sphereS2HemisphereMinus a - sphereS2HemisphereMinus b), norm_nonneg (a - b)]

/-- Exact `stereoDenom` formula `dist q u₀ ^ 2 * stereoDenom (swarmW10StereoAt u₀ q) = 4`. -/
lemma swarmV5Seal_stereoDenom_mul_dist_sq {u₀ q : SphereS2} (hq : q ≠ u₀) :
    dist q u₀ ^ 2 * stereoDenom (swarmW10StereoAt u₀ q) = 4 := by
  set w := swarmW10StereoAt u₀ q
  have hw : swarmW10StereoAtInv u₀ w = q := swarmW10_stereoAt_right_inv u₀ hq
  have hsub : ∀ a b : Euc 3, sphereReflectTo u₀ a - sphereReflectTo u₀ b = sphereReflectTo u₀ (a - b) := by
    intro a b; unfold sphereReflectTo; split_ifs
    · rfl
    · dsimp only; rw [inner_sub_left, mul_sub, sub_div, sub_smul]; abel
  have hdist : dist q u₀ = ‖sphereS2HemisphereMinus w - northPoleS2.1‖ := by
    rw [← hw]
    change ‖sphereReflectTo u₀ (sphereS2HemisphereMinus w) - u₀.1‖ = _
    rw [← sphereReflectTo_northPole u₀, hsub, sphereReflectTo_norm]
  have hsq : ‖sphereS2HemisphereMinus w - northPoleS2.1‖ ^ 2 = 4 / stereoDenom w := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hdn : stereoDenom w ≠ 0 := (stereoDenom_pos w).ne'
    simp [sphereS2HemisphereMinus, northPoleS2]
    field_simp [hdn]; unfold stereoDenom; simp only [sq_abs]; ring
  rw [hdist, hsq, div_mul_cancel₀ _ (stereoDenom_pos w).ne']

/-- Explicit `64`-Lipschitz stereographic segment bound away from `u₀`:
for any `q₀, q₁, q₂` at distance `≥ 1/4` from `u₀`, the stereographic segment between `q₁` and `q₂`
stays within `64 * max (dist q₁ q₀) (dist q₂ q₀)` of `q₀`! -/
lemma swarmV5Seal_stereoSeg_dist_le
    {u₀ q₀ q₁ q₂ : SphereS2}
    (h0 : 1 / 4 ≤ dist q₀ u₀) (h1 : 1 / 4 ≤ dist q₁ u₀) (h2 : 1 / 4 ≤ dist q₂ u₀)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (swarmW10StereoAtInv u₀ ((1 - t) • swarmW10StereoAt u₀ q₁ + t • swarmW10StereoAt u₀ q₂)) q₀ ≤
      64 * max (dist q₁ q₀) (dist q₂ q₀) := by
  have hne0 : q₀ ≠ u₀ := fun h => by rw [h, dist_self] at h0; linarith
  have hne1 : q₁ ≠ u₀ := fun h => by rw [h, dist_self] at h1; linarith
  have hne2 : q₂ ≠ u₀ := fun h => by rw [h, dist_self] at h2; linarith
  set w₀ := swarmW10StereoAt u₀ q₀
  set w₁ := swarmW10StereoAt u₀ q₁
  set w₂ := swarmW10StereoAt u₀ q₂
  set wt := (1 - t) • w₁ + t • w₂
  have hsub : ∀ a b : Euc 3, sphereReflectTo u₀ a - sphereReflectTo u₀ b = sphereReflectTo u₀ (a - b) := by
    intro a b; unfold sphereReflectTo; split_ifs
    · rfl
    · dsimp only; rw [inner_sub_left, mul_sub, sub_div, sub_smul]; abel
  have hdist_inv : ∀ a b : Euc 2,
      dist (swarmW10StereoAtInv u₀ a) (swarmW10StereoAtInv u₀ b) =
        ‖sphereS2HemisphereMinus a - sphereS2HemisphereMinus b‖ := fun a b => by
    change ‖sphereReflectTo u₀ (sphereS2HemisphereMinus a) - sphereReflectTo u₀ (sphereS2HemisphereMinus b)‖ = _
    rw [hsub, sphereReflectTo_norm]
  have hd_le : ∀ {q : SphereS2}, 1 / 4 ≤ dist q u₀ → stereoDenom (swarmW10StereoAt u₀ q) ≤ 64 := by
    intro q hq
    have hqne : q ≠ u₀ := fun h => by rw [h, dist_self] at hq; linarith
    have hid := swarmV5Seal_stereoDenom_mul_dist_sq hqne
    have hsq : (1 / 16 : ℝ) ≤ dist q u₀ ^ 2 := by nlinarith
    nlinarith [stereoDenom_pos (swarmW10StereoAt u₀ q)]
  have hlip_inv : ∀ {q : SphereS2}, 1 / 4 ≤ dist q u₀ →
      ‖swarmW10StereoAt u₀ q - w₀‖ ≤ 32 * dist q q₀ := by
    intro q hq
    have hqne : q ≠ u₀ := fun h => by rw [h, dist_self] at hq; linarith
    have hid := swarmV5Seal_hemiMinus_dist_sq (swarmW10StereoAt u₀ q) w₀
    have hdeq : ‖sphereS2HemisphereMinus (swarmW10StereoAt u₀ q) - sphereS2HemisphereMinus w₀‖ = dist q q₀ := by
      rw [← hdist_inv, swarmW10_stereoAt_right_inv u₀ hqne, swarmW10_stereoAt_right_inv u₀ hne0]
    rw [hdeq] at hid
    have hsd1 := hd_le hq
    have hsd0 := hd_le h0
    have hsq : 4 * ‖swarmW10StereoAt u₀ q - w₀‖ ^ 2 ≤ 4 * (32 * dist q q₀) ^ 2 := by
      have hprod : stereoDenom (swarmW10StereoAt u₀ q) * stereoDenom w₀ ≤ 64 * 64 :=
        mul_le_mul hsd1 hsd0 (stereoDenom_pos w₀).le (by norm_num)
      nlinarith [sq_nonneg (dist q q₀)]
    nlinarith [norm_nonneg (swarmW10StereoAt u₀ q - w₀), dist_nonneg (x := q) (y := q₀)]
  have hwt_w0 : ‖wt - w₀‖ ≤ max ‖w₁ - w₀‖ ‖w₂ - w₀‖ := by
    have heq : wt - w₀ = (1 - t) • (w₁ - w₀) + t • (w₂ - w₀) := by
      dsimp only [wt]; module
    rw [heq]
    calc ‖(1 - t) • (w₁ - w₀) + t • (w₂ - w₀)‖
        ≤ ‖(1 - t) • (w₁ - w₀)‖ + ‖t • (w₂ - w₀)‖ := norm_add_le _ _
      _ = (1 - t) * ‖w₁ - w₀‖ + t * ‖w₂ - w₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * max ‖w₁ - w₀‖ ‖w₂ - w₀‖ + t * max ‖w₁ - w₀‖ ‖w₂ - w₀‖ := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
      _ = max ‖w₁ - w₀‖ ‖w₂ - w₀‖ := by ring
  calc dist (swarmW10StereoAtInv u₀ wt) q₀
      = dist (swarmW10StereoAtInv u₀ wt) (swarmW10StereoAtInv u₀ w₀) := by
          rw [swarmW10_stereoAt_right_inv u₀ hne0]
    _ = ‖sphereS2HemisphereMinus wt - sphereS2HemisphereMinus w₀‖ := hdist_inv wt w₀
    _ ≤ 2 * ‖wt - w₀‖ := swarmV5Seal_hemiMinus_lipschitz wt w₀
    _ ≤ 2 * max ‖w₁ - w₀‖ ‖w₂ - w₀‖ := by linarith
    _ ≤ 2 * max (32 * dist q₁ q₀) (32 * dist q₂ q₀) := by
          gcongr; exact hlip_inv h1; exact hlip_inv h2
    _ = 64 * max (dist q₁ q₀) (dist q₂ q₀) := by
          rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 32)]; ring

/-- Exact affine identity: a line segment in an inner-cap disc maps to `swarmW10StereoAtInv`
of the linear interpolation in stereographic coordinates (independent of `flip_b, c, x₀`!). -/
lemma swarmV5Seal_innerCap_seg_eq_stereoSeg
    (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (x₀ : Euc 2)
    (x₁ x₂ : ClosedD2) (t : Set.Icc (0 : ℝ) 1) :
    let φ : Euc 2 → SphereS2 := fun z =>
      swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (z - x₀)))
    φ (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2).1 =
      swarmW10StereoAtInv u₀
        ((1 - t.1) • swarmW10StereoAt u₀ (φ x₁.1) + t.1 • swarmW10StereoAt u₀ (φ x₂.1)) := by
  intro φ
  have hφ : ∀ z : Euc 2, φ z = swarmW10StereoAtInv u₀ (flipEuc2 flip_b (c • (z - x₀))) := fun z =>
    swarmW12_sphereFlipHomeo_stereoAtInv u₀ flip_b (c • (z - x₀))
  rw [hφ, hφ, hφ, swarmW10_stereoAt_left_inv, swarmW10_stereoAt_left_inv]
  congr 1
  have hlin : (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2).1 - x₀ =
      (1 - t.1) • (x₁.1 - x₀) + t.1 • (x₂.1 - x₀) := by
    change (1 - t.1) • x₁.1 + t.1 • x₂.1 - x₀ = _; module
  rw [hlin, smul_add, smul_smul, smul_smul, mul_comm c (1 - t.1), mul_comm c t.1,
    ← smul_smul, ← smul_smul]
  have hfl : ∀ a b : Euc 2, ∀ r s : ℝ,
      flipEuc2 flip_b (r • a + s • b) = r • flipEuc2 flip_b a + s • flipEuc2 flip_b b := by
    intro a b r s
    change (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2) (r • a + s • b) =
      r • (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2) a + s • (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2) b
    rw [map_add, map_smul, map_smul]
  exact hfl (c • (x₁.1 - x₀)) (c • (x₂.1 - x₀)) (1 - t.1) t.1

/-- `symCapBPoint` is `(1/4)`-Lipschitz in `u : ClosedD2`. -/
lemma swarmV5Seal_symCapBPoint_lipschitz (signPos : Bool) (u v : ClosedD2) :
    dist (symCapBPoint u signPos) (symCapBPoint v signPos) ≤ (1 / 4 : ℝ) * dist u.1 v.1 := by
  have hu2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp u.2, norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hv2 : v.1 0 ^ 2 + v.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  set su := Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)
  set sv := Real.sqrt (1 - (v.1 0 / 8) ^ 2 - (v.1 1 / 8) ^ 2)
  have hsu_gt : 7 / 8 < su := by
    have h1 : (7 / 8 : ℝ) ^ 2 < su ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hsv_gt : 7 / 8 < sv := by
    have h1 : (7 / 8 : ℝ) ^ 2 < sv ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - (v.1 0 / 8) ^ 2 - (v.1 1 / 8) ^ 2)]
  have hdiff_sq : (su - sv) * (su + sv) =
      ((v.1 0 - u.1 0) * (v.1 0 + u.1 0) + (v.1 1 - u.1 1) * (v.1 1 + u.1 1)) / 64 := by
    have h1 : su ^ 2 = 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := Real.sq_sqrt (by nlinarith)
    have h2 : sv ^ 2 = 1 - (v.1 0 / 8) ^ 2 - (v.1 1 / 8) ^ 2 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hds_sq : (su - sv) ^ 2 ≤ (1 / 64 : ℝ) * ((u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2) := by
    have hcs : ((v.1 0 - u.1 0) * (v.1 0 + u.1 0) + (v.1 1 - u.1 1) * (v.1 1 + u.1 1)) ^ 2 ≤
        ((v.1 0 - u.1 0) ^ 2 + (v.1 1 - u.1 1) ^ 2) * ((v.1 0 + u.1 0) ^ 2 + (v.1 1 + u.1 1) ^ 2) := by
      nlinarith [sq_nonneg ((v.1 0 - u.1 0) * (v.1 1 + u.1 1) - (v.1 1 - u.1 1) * (v.1 0 + u.1 0))]
    have hsum_le : (v.1 0 + u.1 0) ^ 2 + (v.1 1 + u.1 1) ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg (v.1 0 - u.1 0), sq_nonneg (v.1 1 - u.1 1)]
    have h1 : (su - sv) ^ 2 * (su + sv) ^ 2 ≤
        ((u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2) * 4 / (64 * 64) := by
      have hl : (su - sv) ^ 2 * (su + sv) ^ 2 = ((su - sv) * (su + sv)) ^ 2 := by ring
      rw [hl, hdiff_sq, div_pow]
      have hnum : ((v.1 0 - u.1 0) * (v.1 0 + u.1 0) + (v.1 1 - u.1 1) * (v.1 1 + u.1 1)) ^ 2 ≤
          ((u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2) * 4 := by
        have : (v.1 0 - u.1 0) ^ 2 + (v.1 1 - u.1 1) ^ 2 = (u.1 0 - v.1 0) ^ 2 + (u.1 1 - v.1 1) ^ 2 := by ring
        nlinarith [sq_nonneg (u.1 0 - v.1 0), sq_nonneg (u.1 1 - v.1 1)]
      nlinarith
    have hsp : (7 / 4 : ℝ) ^ 2 < (su + sv) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (su - sv), sq_nonneg (u.1 0 - v.1 0), sq_nonneg (u.1 1 - v.1 1)]
  have hsq : dist (symCapBPoint u signPos) (symCapBPoint v signPos) ^ 2 ≤ ((1 / 4 : ℝ) * dist u.1 v.1) ^ 2 := by
    rw [mul_pow, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    cases signPos <;>
      simp only [PiLp.sub_apply, symCapBPoint, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
        Real.norm_eq_abs, sq_abs] <;> nlinarith [hds_sq]
  nlinarith [dist_nonneg (x := symCapBPoint u signPos) (y := symCapBPoint v signPos),
    dist_nonneg (x := u.1) (y := v.1)]

/-- `symCapAPoint` is `(1/4)`-Lipschitz in `u : ClosedD2`. -/
lemma swarmV5Seal_symCapAPoint_lipschitz (signPos : Bool) (u v : ClosedD2) :
    dist (symCapAPoint u signPos) (symCapAPoint v signPos) ≤ (1 / 4 : ℝ) * dist u.1 v.1 := by
  have hEq : dist (symCapAPoint u signPos) (symCapAPoint v signPos) ^ 2 =
      dist (symCapBPoint u signPos) (symCapBPoint v signPos) ^ 2 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    cases signPos <;>
      simp only [PiLp.sub_apply, symCapAPoint, symCapBPoint, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
        Real.norm_eq_abs, sq_abs] <;> ring
  have hB := swarmV5Seal_symCapBPoint_lipschitz signPos u v
  nlinarith [dist_nonneg (x := symCapAPoint u signPos) (y := symCapAPoint v signPos),
    dist_nonneg (x := symCapBPoint u signPos) (y := symCapBPoint v signPos),
    dist_nonneg (x := u.1) (y := v.1)]

/-- **Cap B Decomposition**: any `q : SphereS2` with `symRadSqB q.1 ≤ 1/64` equals
`symCapBPoint u signPos` for explicit `u ∈ ClosedD2` and `signPos = decide (0 ≤ q.1 2)`. -/
lemma swarmV5Seal_symCapB_decomp {q : SphereS2} (hB : symRadSqB q.1 ≤ 1 / 64) :
    ∃ (u : ClosedD2) (signPos : Bool), q = symCapBPoint u signPos := by
  have ⟨hz_gt, hax, hrad⟩ := sphereS2_of_symRadSqB_le (hB.trans (by norm_num))
  have hsq_xy : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ 1 / 64 := by linarith
  let u : ClosedD2 := ⟨WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1], by
    rw [mem_closedBall_zero_iff]
    have hnsq : ‖(WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 1] : Euc 2)]⟩
  refine ⟨u, decide (0 ≤ q.1 2), Subtype.ext ?_⟩
  have hsq := sphereS2_coord_sq_sum q
  have hrad_eq : 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 = q.1 2 ^ 2 := by simp [u]; linarith
  ext i; fin_cases i
  · simp [symCapBPoint, u]
  · simp [symCapBPoint, u]
  · change q.1 2 = (if decide (0 ≤ q.1 2) then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)
    rw [hrad_eq]
    by_cases h0 : 0 ≤ q.1 2
    · simp only [decide_eq_true_eq.mpr h0, ↓reduceIte, one_mul, Real.sqrt_sq h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp h0), neg_neg]

/-- **Cap A Decomposition**: any `q : SphereS2` with `symRadSqA q.1 ≤ 1/64` equals
`symCapAPoint u signPos` for explicit `u ∈ ClosedD2` and `signPos = decide (0 ≤ q.1 1)`. -/
lemma swarmV5Seal_symCapA_decomp {q : SphereS2} (hA : symRadSqA q.1 ≤ 1 / 64) :
    ∃ (u : ClosedD2) (signPos : Bool), q = symCapAPoint u signPos := by
  have ⟨hy_gt, hax, hrad⟩ := sphereS2_of_symRadSqA_le (hA.trans (by norm_num))
  have hsq_xz : q.1 0 ^ 2 + q.1 2 ^ 2 ≤ 1 / 64 := by linarith
  let u : ClosedD2 := ⟨WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2], by
    rw [mem_closedBall_zero_iff]
    have hnsq : ‖(WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * q.1 0, 8 * q.1 2] : Euc 2)]⟩
  refine ⟨u, decide (0 ≤ q.1 1), Subtype.ext ?_⟩
  have hsq := sphereS2_coord_sq_sum q
  have hrad_eq : 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 = q.1 1 ^ 2 := by simp [u]; linarith
  ext i; fin_cases i
  · simp [symCapAPoint, u]
  · change q.1 1 = (if decide (0 ≤ q.1 1) then (1 : ℝ) else -1) * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)
    rw [hrad_eq]
    by_cases h0 : 0 ≤ q.1 1
    · simp only [decide_eq_true_eq.mpr h0, ↓reduceIte, one_mul, Real.sqrt_sq h0]
    · simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
        Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp h0), neg_neg]
  · simp [symCapAPoint, u]

/-- **Cap B Stereographic Segment Containment**:
for ANY `u₀ : SphereS2` with `1/2 ≤ u₀.1 0`, ANY `p₀ : ClosedD2` and `r_box, r_in > 0` with
`‖p₀‖ + r_box ≤ 1`, `r_in ≤ r_box / 256`, `r_in ≤ 1 / 256`, and ANY `u₁, u₂ ∈ closedBall p₀ r_in`,
the stereographic segment between `symCapBPoint u₁ signPos` and `symCapBPoint u₂ signPos` stays
entirely in `symCapBPoint (u_t) signPos` for an explicit continuous `u_t : Icc 0 1 → ClosedD2`
inside `closedBall p₀ r_box`! -/
lemma swarmV5Seal_stereoSeg_capB
    {u₀ : SphereS2} (hu₀ : 1 / 2 ≤ u₀.1 0) (signPos : Bool)
    {p₀ u₁ u₂ : ClosedD2} {r_box r_in : ℝ}
    (hp₀ : ‖(p₀ : Euc 2)‖ + r_box ≤ 1) (hr_in_box : r_in ≤ r_box / 256) (hr_in_256 : r_in ≤ 1 / 256)
    (hu₁ : u₁.1 ∈ Metric.closedBall p₀.1 r_in) (hu₂ : u₂.1 ∈ Metric.closedBall p₀.1 r_in) :
    ∃ u_seg : C(Set.Icc (0 : ℝ) 1, ClosedD2),
      u_seg swarmUnitI0 = u₁ ∧ u_seg swarmUnitI1 = u₂ ∧
      (∀ t : Set.Icc (0 : ℝ) 1, (u_seg t).1 ∈ Metric.closedBall p₀.1 r_box) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        swarmW10StereoAtInv u₀
          ((1 - t.1) • swarmW10StereoAt u₀ (symCapBPoint u₁ signPos) +
           t.1 • swarmW10StereoAt u₀ (symCapBPoint u₂ signPos)) =
        symCapBPoint (u_seg t) signPos) := by
  let q₀ := symCapBPoint p₀ signPos
  let q₁ := symCapBPoint u₁ signPos
  let q₂ := symCapBPoint u₂ signPos
  have hdist_u0 : ∀ u : ClosedD2, 1 / 4 ≤ dist (symCapBPoint u signPos) u₀ := fun u => by
    have hu : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
    have h0 : (symCapBPoint u signPos).1 0 ≤ 1 / 8 := by
      change u.1 0 / 8 ≤ 1 / 8; linarith [(abs_le.mp hu).2]
    have hcoord : |u₀.1 0 - (symCapBPoint u signPos).1 0| ≤ dist (symCapBPoint u signPos) u₀ := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₀.1 - (symCapBPoint u signPos).1) (0 : Fin 3)
    have hge : 1 / 4 ≤ u₀.1 0 - (symCapBPoint u signPos).1 0 := by linarith
    exact hge.trans ((le_abs_self _).trans hcoord)
  let q_seg : Set.Icc (0 : ℝ) 1 → SphereS2 := fun t =>
    swarmW10StereoAtInv u₀ ((1 - t.1) • swarmW10StereoAt u₀ q₁ + t.1 • swarmW10StereoAt u₀ q₂)
  have hq_cont : Continuous q_seg := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_sphereReflectTo u₀).comp
      ((contDiff_sphereS2HemisphereMinus.continuous).comp
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)))
  have hq_dist : ∀ t : Set.Icc (0 : ℝ) 1, dist (q_seg t) q₀ ≤ 16 * r_in := fun t => by
    have h1 := swarmV5Seal_stereoSeg_dist_le (hdist_u0 p₀) (hdist_u0 u₁) (hdist_u0 u₂) t.2.1 t.2.2
    have hq1 : dist q₁ q₀ ≤ (1 / 4) * r_in :=
      (swarmV5Seal_symCapBPoint_lipschitz signPos u₁ p₀).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hu₁) (by norm_num))
    have hq2 : dist q₂ q₀ ≤ (1 / 4) * r_in :=
      (swarmV5Seal_symCapBPoint_lipschitz signPos u₂ p₀).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hu₂) (by norm_num))
    exact h1.trans (by have := max_le hq1 hq2; linarith)
  have hu_in_box : ∀ t : Set.Icc (0 : ℝ) 1,
      (WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2) ∈ Metric.closedBall p₀.1 r_box := fun t => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2) - p₀.1‖ ^ 2 ≤
        (8 * dist (q_seg t) q₀) ^ 2 := by
      rw [mul_pow, Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, q₀, symCapBPoint, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((q_seg t).1 2 - (symCapBPoint p₀ signPos).1 2)]
    have hle : ‖(WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2) - p₀.1‖ ≤ 8 * dist (q_seg t) q₀ := by
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2) - p₀.1),
        dist_nonneg (x := q_seg t) (y := q₀)]
    have hr_in_nn : 0 ≤ r_in := dist_nonneg.trans (Metric.mem_closedBall.mp hu₁)
    linarith [hq_dist t, hr_in_box, hr_in_nn]
  have hu_mem : ∀ t : Set.Icc (0 : ℝ) 1,
      (WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2) ∈ ClosedD2 := fun t => by
    rw [mem_closedBall_zero_iff]
    have h1 := Metric.mem_closedBall.mp (hu_in_box t)
    rw [dist_eq_norm] at h1
    have htri := norm_add_le ((WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2) - p₀.1) p₀.1
    rw [sub_add_cancel] at htri
    linarith
  let u_seg : C(Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun t => ⟨WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1], hu_mem t⟩, by
      refine Continuous.subtype_mk ?_ _
      have hc0 : Continuous (fun t => 8 * (q_seg t).1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp hq_cont))
      have hc1 : Continuous (fun t => 8 * (q_seg t).1 1) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp hq_cont))
      have heq : (fun t => (WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 1] : Euc 2)) =
          fun t => WithLp.toLp 2 (fun i : Fin 2 => ![fun t => 8 * (q_seg t).1 0,
            fun t => 8 * (q_seg t).1 1] i t) := by funext t; ext i; fin_cases i <;> rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact hc0; exact hc1)⟩
  have hne1 : q₁ ≠ u₀ := fun h => by
    have hd : 1 / 4 ≤ dist q₁ u₀ := hdist_u0 u₁; rw [h, dist_self] at hd; linarith
  have hne2 : q₂ ≠ u₀ := fun h => by
    have hd : 1 / 4 ≤ dist q₂ u₀ := hdist_u0 u₂; rw [h, dist_self] at hd; linarith
  refine ⟨u_seg, ?_, ?_, hu_in_box, ?_⟩
  · apply Subtype.ext; ext i; fin_cases i
    · change 8 * (q_seg swarmUnitI0).1 0 = u₁.1 0
      have h0 : q_seg swarmUnitI0 = q₁ := by
        dsimp only [q_seg, swarmUnitI0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact swarmW10_stereoAt_right_inv u₀ hne1
      rw [h0]; simp [q₁, symCapBPoint]; ring
    · change 8 * (q_seg swarmUnitI0).1 1 = u₁.1 1
      have h0 : q_seg swarmUnitI0 = q₁ := by
        dsimp only [q_seg, swarmUnitI0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact swarmW10_stereoAt_right_inv u₀ hne1
      rw [h0]; simp [q₁, symCapBPoint]; ring
  · apply Subtype.ext; ext i; fin_cases i
    · change 8 * (q_seg swarmUnitI1).1 0 = u₂.1 0
      have h1 : q_seg swarmUnitI1 = q₂ := by
        dsimp only [q_seg, swarmUnitI1]; simp only [sub_self, zero_smul, one_smul, zero_add]
        exact swarmW10_stereoAt_right_inv u₀ hne2
      rw [h1]; simp [q₂, symCapBPoint]; ring
    · change 8 * (q_seg swarmUnitI1).1 1 = u₂.1 1
      have h1 : q_seg swarmUnitI1 = q₂ := by
        dsimp only [q_seg, swarmUnitI1]; simp only [sub_self, zero_smul, one_smul, zero_add]
        exact swarmW10_stereoAt_right_inv u₀ hne2
      rw [h1]; simp [q₂, symCapBPoint]; ring
  · intro t
    apply Subtype.ext
    have hsq := sphereS2_coord_sq_sum (q_seg t)
    have hrad_eq : 1 - ((u_seg t).1 0 / 8) ^ 2 - ((u_seg t).1 1 / 8) ^ 2 = (q_seg t).1 2 ^ 2 := by
      simp [u_seg]; linarith
    have hp0_sq : p₀.1 0 ^ 2 + p₀.1 1 ^ 2 ≤ 1 := by
      have h1 : ‖p₀.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p₀.2, norm_nonneg p₀.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hsqrt_gt : 7 / 8 < Real.sqrt (1 - (p₀.1 0 / 8) ^ 2 - (p₀.1 1 / 8) ^ 2) := by
      have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (p₀.1 0 / 8) ^ 2 - (p₀.1 1 / 8) ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 - (p₀.1 0 / 8) ^ 2 - (p₀.1 1 / 8) ^ 2)]
    have hdiff2 : |(q_seg t).1 2 - q₀.1 2| ≤ 1 / 16 := by
      have hle : |(q_seg t).1 2 - q₀.1 2| ≤ dist (q_seg t) q₀ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((q_seg t).1 - q₀.1) (2 : Fin 3)
      linarith [hq_dist t, hr_in_256]
    ext i; fin_cases i
    · change (q_seg t).1 0 = (u_seg t).1 0 / 8; simp [u_seg]
    · change (q_seg t).1 1 = (u_seg t).1 1 / 8; simp [u_seg]
    · change (q_seg t).1 2 = (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - ((u_seg t).1 0 / 8) ^ 2 - ((u_seg t).1 1 / 8) ^ 2)
      rw [hrad_eq]
      cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        have hq0_neg : q₀.1 2 < -(7 / 8 : ℝ) := by
          change -1 * Real.sqrt _ < _; linarith
        have hqt_neg : (q_seg t).1 2 < 0 := by linarith [(abs_le.mp hdiff2).2]
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hqt_neg, neg_neg]
      · simp only [↓reduceIte, one_mul]
        have hq0_pos : 7 / 8 < q₀.1 2 := by
          change _ < 1 * Real.sqrt _; linarith
        have hqt_pos : 0 ≤ (q_seg t).1 2 := by linarith [(abs_le.mp hdiff2).1]
        rw [Real.sqrt_sq hqt_pos]

/-- **Cap A Stereographic Segment Containment**: symmetric twin of `swarmV5Seal_stereoSeg_capB`. -/
lemma swarmV5Seal_stereoSeg_capA
    {u₀ : SphereS2} (hu₀ : 1 / 2 ≤ u₀.1 0) (signPos : Bool)
    {p₀ u₁ u₂ : ClosedD2} {r_box r_in : ℝ}
    (hp₀ : ‖(p₀ : Euc 2)‖ + r_box ≤ 1) (hr_in_box : r_in ≤ r_box / 256) (hr_in_256 : r_in ≤ 1 / 256)
    (hu₁ : u₁.1 ∈ Metric.closedBall p₀.1 r_in) (hu₂ : u₂.1 ∈ Metric.closedBall p₀.1 r_in) :
    ∃ u_seg : C(Set.Icc (0 : ℝ) 1, ClosedD2),
      u_seg swarmUnitI0 = u₁ ∧ u_seg swarmUnitI1 = u₂ ∧
      (∀ t : Set.Icc (0 : ℝ) 1, (u_seg t).1 ∈ Metric.closedBall p₀.1 r_box) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        swarmW10StereoAtInv u₀
          ((1 - t.1) • swarmW10StereoAt u₀ (symCapAPoint u₁ signPos) +
           t.1 • swarmW10StereoAt u₀ (symCapAPoint u₂ signPos)) =
        symCapAPoint (u_seg t) signPos) := by
  let q₀ := symCapAPoint p₀ signPos
  let q₁ := symCapAPoint u₁ signPos
  let q₂ := symCapAPoint u₂ signPos
  have hdist_u0 : ∀ u : ClosedD2, 1 / 4 ≤ dist (symCapAPoint u signPos) u₀ := fun u => by
    have hu : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
    have h0 : (symCapAPoint u signPos).1 0 ≤ 1 / 8 := by
      change u.1 0 / 8 ≤ 1 / 8; linarith [(abs_le.mp hu).2]
    have hcoord : |u₀.1 0 - (symCapAPoint u signPos).1 0| ≤ dist (symCapAPoint u signPos) u₀ := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u₀.1 - (symCapAPoint u signPos).1) (0 : Fin 3)
    have hge : 1 / 4 ≤ u₀.1 0 - (symCapAPoint u signPos).1 0 := by linarith
    exact hge.trans ((le_abs_self _).trans hcoord)
  let q_seg : Set.Icc (0 : ℝ) 1 → SphereS2 := fun t =>
    swarmW10StereoAtInv u₀ ((1 - t.1) • swarmW10StereoAt u₀ q₁ + t.1 • swarmW10StereoAt u₀ q₂)
  have hq_cont : Continuous q_seg := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_sphereReflectTo u₀).comp
      ((contDiff_sphereS2HemisphereMinus.continuous).comp
        (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)))
  have hq_dist : ∀ t : Set.Icc (0 : ℝ) 1, dist (q_seg t) q₀ ≤ 16 * r_in := fun t => by
    have h1 := swarmV5Seal_stereoSeg_dist_le (hdist_u0 p₀) (hdist_u0 u₁) (hdist_u0 u₂) t.2.1 t.2.2
    have hq1 : dist q₁ q₀ ≤ (1 / 4) * r_in :=
      (swarmV5Seal_symCapAPoint_lipschitz signPos u₁ p₀).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hu₁) (by norm_num))
    have hq2 : dist q₂ q₀ ≤ (1 / 4) * r_in :=
      (swarmV5Seal_symCapAPoint_lipschitz signPos u₂ p₀).trans
        (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hu₂) (by norm_num))
    exact h1.trans (by have := max_le hq1 hq2; linarith)
  have hu_in_box : ∀ t : Set.Icc (0 : ℝ) 1,
      (WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2) ∈ Metric.closedBall p₀.1 r_box := fun t => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2) - p₀.1‖ ^ 2 ≤
        (8 * dist (q_seg t) q₀) ^ 2 := by
      rw [mul_pow, Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, q₀, symCapAPoint, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((q_seg t).1 1 - (symCapAPoint p₀ signPos).1 1)]
    have hle : ‖(WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2) - p₀.1‖ ≤ 8 * dist (q_seg t) q₀ := by
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2) - p₀.1),
        dist_nonneg (x := q_seg t) (y := q₀)]
    have hr_in_nn : 0 ≤ r_in := dist_nonneg.trans (Metric.mem_closedBall.mp hu₁)
    linarith [hq_dist t, hr_in_box, hr_in_nn]
  have hu_mem : ∀ t : Set.Icc (0 : ℝ) 1,
      (WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2) ∈ ClosedD2 := fun t => by
    rw [mem_closedBall_zero_iff]
    have h1 := Metric.mem_closedBall.mp (hu_in_box t)
    rw [dist_eq_norm] at h1
    have htri := norm_add_le ((WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2) - p₀.1) p₀.1
    rw [sub_add_cancel] at htri
    linarith
  let u_seg : C(Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun t => ⟨WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2], hu_mem t⟩, by
      refine Continuous.subtype_mk ?_ _
      have hc0 : Continuous (fun t => 8 * (q_seg t).1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp hq_cont))
      have hc2 : Continuous (fun t => 8 * (q_seg t).1 2) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp hq_cont))
      have heq : (fun t => (WithLp.toLp 2 ![8 * (q_seg t).1 0, 8 * (q_seg t).1 2] : Euc 2)) =
          fun t => WithLp.toLp 2 (fun i : Fin 2 => ![fun t => 8 * (q_seg t).1 0,
            fun t => 8 * (q_seg t).1 2] i t) := by funext t; ext i; fin_cases i <;> rfl
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact hc0; exact hc2)⟩
  have hne1 : q₁ ≠ u₀ := fun h => by
    have hd : 1 / 4 ≤ dist q₁ u₀ := hdist_u0 u₁; rw [h, dist_self] at hd; linarith
  have hne2 : q₂ ≠ u₀ := fun h => by
    have hd : 1 / 4 ≤ dist q₂ u₀ := hdist_u0 u₂; rw [h, dist_self] at hd; linarith
  refine ⟨u_seg, ?_, ?_, hu_in_box, ?_⟩
  · apply Subtype.ext; ext i; fin_cases i
    · change 8 * (q_seg swarmUnitI0).1 0 = u₁.1 0
      have h0 : q_seg swarmUnitI0 = q₁ := by
        dsimp only [q_seg, swarmUnitI0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact swarmW10_stereoAt_right_inv u₀ hne1
      rw [h0]; simp [q₁, symCapAPoint]; ring
    · change 8 * (q_seg swarmUnitI0).1 2 = u₁.1 1
      have h0 : q_seg swarmUnitI0 = q₁ := by
        dsimp only [q_seg, swarmUnitI0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
        exact swarmW10_stereoAt_right_inv u₀ hne1
      rw [h0]; simp [q₁, symCapAPoint]; ring
  · apply Subtype.ext; ext i; fin_cases i
    · change 8 * (q_seg swarmUnitI1).1 0 = u₂.1 0
      have h1 : q_seg swarmUnitI1 = q₂ := by
        dsimp only [q_seg, swarmUnitI1]; simp only [sub_self, zero_smul, one_smul, zero_add]
        exact swarmW10_stereoAt_right_inv u₀ hne2
      rw [h1]; simp [q₂, symCapAPoint]; ring
    · change 8 * (q_seg swarmUnitI1).1 2 = u₂.1 1
      have h1 : q_seg swarmUnitI1 = q₂ := by
        dsimp only [q_seg, swarmUnitI1]; simp only [sub_self, zero_smul, one_smul, zero_add]
        exact swarmW10_stereoAt_right_inv u₀ hne2
      rw [h1]; simp [q₂, symCapAPoint]; ring
  · intro t
    apply Subtype.ext
    have hsq := sphereS2_coord_sq_sum (q_seg t)
    have hrad_eq : 1 - ((u_seg t).1 0 / 8) ^ 2 - ((u_seg t).1 1 / 8) ^ 2 = (q_seg t).1 1 ^ 2 := by
      simp [u_seg]; linarith
    have hp0_sq : p₀.1 0 ^ 2 + p₀.1 1 ^ 2 ≤ 1 := by
      have h1 : ‖p₀.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p₀.2, norm_nonneg p₀.1]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hsqrt_gt : 7 / 8 < Real.sqrt (1 - (p₀.1 0 / 8) ^ 2 - (p₀.1 1 / 8) ^ 2) := by
      have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (p₀.1 0 / 8) ^ 2 - (p₀.1 1 / 8) ^ 2)) ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith)]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 - (p₀.1 0 / 8) ^ 2 - (p₀.1 1 / 8) ^ 2)]
    have hdiff1 : |(q_seg t).1 1 - q₀.1 1| ≤ 1 / 16 := by
      have hle : |(q_seg t).1 1 - q₀.1 1| ≤ dist (q_seg t) q₀ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((q_seg t).1 - q₀.1) (1 : Fin 3)
      linarith [hq_dist t, hr_in_256]
    ext i; fin_cases i
    · change (q_seg t).1 0 = (u_seg t).1 0 / 8; simp [u_seg]
    · change (q_seg t).1 1 = (if signPos then (1 : ℝ) else -1) * Real.sqrt (1 - ((u_seg t).1 0 / 8) ^ 2 - ((u_seg t).1 1 / 8) ^ 2)
      rw [hrad_eq]
      cases signPos
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        have hq0_neg : q₀.1 1 < -(7 / 8 : ℝ) := by
          change -1 * Real.sqrt _ < _; linarith
        have hqt_neg : (q_seg t).1 1 < 0 := by linarith [(abs_le.mp hdiff1).2]
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hqt_neg, neg_neg]
      · simp only [↓reduceIte, one_mul]
        have hq0_pos : 7 / 8 < q₀.1 1 := by
          change _ < 1 * Real.sqrt _; linarith
        have hqt_pos : 0 ≤ (q_seg t).1 1 := by linarith [(abs_le.mp hdiff1).1]
        rw [Real.sqrt_sq hqt_pos]
    · change (q_seg t).1 2 = (u_seg t).1 1 / 8; simp [u_seg]

section SymPushSheetsManifold

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Normal-fiber offset in `M_B` induced by evaluating `S.sphere.framing` at `(symCapBPoint u signPos, off)`. -/
def swarmV5SealSymPushSheetB
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (off : ClosedD2) (signPos : Bool) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![(S.η / η_M) * off.1 0,
      (if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)], by
    rw [mem_closedBall_zero_iff]
    have h0 : |off.1 0| ≤ 1 := (PiLp.norm_apply_le off.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp off.2)
    have h1 : |off.1 1| ≤ 1 := (PiLp.norm_apply_le off.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp off.2)
    have ha : |(S.η / η_M) * off.1 0| ≤ S.η / η_M := by
      rw [abs_mul, abs_of_pos (div_pos S.η_pos hηM)]
      exact (mul_le_mul_of_nonneg_left h0 (div_pos S.η_pos hηM).le).trans (by rw [mul_one])
    have hb_num : |ε + S.η * off.1 1| ≤ ε + S.η := by
      have hle : |S.η * off.1 1| ≤ S.η := by
        rw [abs_mul, abs_of_pos S.η_pos]
        exact (mul_le_mul_of_nonneg_left h1 S.η_pos.le).trans (by rw [mul_one])
      exact (abs_add_le _ _).trans (by rw [abs_of_pos hε0]; linarith)
    have hb : |(if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)| ≤ (ε + S.η) / η_M := by
      rw [abs_mul, abs_div, abs_of_pos hηM]
      have hs : |(if signPos then (1 : ℝ) else -1)| = 1 := by cases signPos <;> norm_num
      rw [hs, one_mul]; exact div_le_div_of_nonneg_right hb_num hηM.le
    have hsum : S.η / η_M + (ε + S.η) / η_M ≤ 3 / 4 := by
      rw [← add_div, div_le_iff₀ hηM]; linarith [S.ε_bound]
    have hnsq : ‖(WithLp.toLp 2 ![(S.η / η_M) * off.1 0,
        (if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      nlinarith [abs_nonneg ((S.η / η_M) * off.1 0),
        abs_nonneg ((if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)),
        div_pos S.η_pos hηM, div_pos (add_pos hε0 S.η_pos) hηM]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(S.η / η_M) * off.1 0,
      (if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)] : Euc 2)]⟩

/-- Normal-fiber offset in `M_A` induced by evaluating `S.sphere.framing` at `(symCapAPoint u signPos, off)`. -/
def swarmV5SealSymPushSheetA
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (off : ClosedD2) (signPos : Bool) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![-(S.η / η_M) * off.1 0,
      (if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)], by
    have hB := mem_closedBall_zero_iff.mp (swarmV5SealSymPushSheetB S hε0 hηM off signPos).2
    rw [mem_closedBall_zero_iff]
    have hEq : ‖(WithLp.toLp 2 ![-(S.η / η_M) * off.1 0,
        (if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)] : Euc 2)‖ ^ 2 =
        ‖((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [swarmV5SealSymPushSheetB]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(S.η / η_M) * off.1 0,
      (if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)] : Euc 2),
      norm_nonneg ((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2)]⟩

lemma swarmV5SealSymPushSheetB_norm_le
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (off : ClosedD2) (signPos : Bool) :
    ‖((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2)‖ ≤ 2 * ε / η_M := by
  have h0 : |off.1 0| ≤ 1 := (PiLp.norm_apply_le off.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp off.2)
  have h1 : |off.1 1| ≤ 1 := (PiLp.norm_apply_le off.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp off.2)
  have hηε : S.η ≤ ε / 2 := S.η_le.trans (min_le_left _ _)
  have ha : |(S.η / η_M) * off.1 0| ≤ S.η / η_M := by
    rw [abs_mul, abs_of_pos (div_pos S.η_pos hηM)]
    exact (mul_le_mul_of_nonneg_left h0 (div_pos S.η_pos hηM).le).trans (by rw [mul_one])
  have hb_num : |ε + S.η * off.1 1| ≤ ε + S.η := by
    have hle : |S.η * off.1 1| ≤ S.η := by
      rw [abs_mul, abs_of_pos S.η_pos]
      exact (mul_le_mul_of_nonneg_left h1 S.η_pos.le).trans (by rw [mul_one])
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hε0]; linarith)
  have hb : |(if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)| ≤ (ε + S.η) / η_M := by
    rw [abs_mul, abs_div, abs_of_pos hηM]
    have hs : |(if signPos then (1 : ℝ) else -1)| = 1 := by cases signPos <;> norm_num
    rw [hs, one_mul]; exact div_le_div_of_nonneg_right hb_num hηM.le
  have hsum : S.η / η_M + (ε + S.η) / η_M ≤ 2 * ε / η_M := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hηM.le
  have hsq : ‖((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2)‖ ^ 2 ≤ (2 * ε / η_M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [swarmV5SealSymPushSheetB, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
    nlinarith [abs_nonneg ((S.η / η_M) * off.1 0),
      abs_nonneg ((if signPos then (1 : ℝ) else -1) * ((ε + S.η * off.1 1) / η_M)),
      div_pos S.η_pos hηM, div_pos (add_pos hε0 S.η_pos) hηM]
  nlinarith [norm_nonneg ((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2),
    div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ε) hηM.le]

lemma swarmV5SealSymPushSheetA_norm_le
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (off : ClosedD2) (signPos : Bool) :
    ‖((swarmV5SealSymPushSheetA S hε0 hηM off signPos) : Euc 2)‖ ≤ 2 * ε / η_M := by
  have hB := swarmV5SealSymPushSheetB_norm_le S hε0 hηM off signPos
  have hEq : ‖((swarmV5SealSymPushSheetA S hε0 hηM off signPos) : Euc 2)‖ ^ 2 =
      ‖((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [swarmV5SealSymPushSheetA, swarmV5SealSymPushSheetB]
  nlinarith [norm_nonneg ((swarmV5SealSymPushSheetA S hε0 hηM off signPos) : Euc 2),
    norm_nonneg ((swarmV5SealSymPushSheetB S hε0 hηM off signPos) : Euc 2),
    div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ε) hηM.le]

lemma swarmV5SealSymPushSheetB_ne_flip
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (off : ClosedD2) (signPos : Bool) :
    swarmV5SealSymPushSheetB S hε0 hηM off signPos ≠
      swarmV5SealSymPushSheetB S hε0 hηM off (!signPos) := by
  intro h
  have h1 := congrArg (fun w : ClosedD2 => w.1 1) h
  have hoff1 : |off.1 1| ≤ 1 := (PiLp.norm_apply_le off.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp off.2)
  have hpos : 0 < (ε + S.η * off.1 1) / η_M := by
    refine div_pos ?_ hηM
    have hηε : S.η ≤ ε / 2 := S.η_le.trans (min_le_left _ _)
    have hge : -S.η ≤ S.η * off.1 1 := by
      have := (abs_le.mp hoff1).1
      nlinarith [S.η_pos]
    linarith
  cases signPos <;> simp [swarmV5SealSymPushSheetB] at h1 <;> linarith

lemma swarmV5SealSymPushSheetA_ne_flip
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (off : ClosedD2) (signPos : Bool) :
    swarmV5SealSymPushSheetA S hε0 hηM off signPos ≠
      swarmV5SealSymPushSheetA S hε0 hηM off (!signPos) := by
  intro h
  have h1 := congrArg (fun w : ClosedD2 => w.1 1) h
  have hoff1 : |off.1 1| ≤ 1 := (PiLp.norm_apply_le off.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp off.2)
  have hpos : 0 < (ε + S.η * off.1 1) / η_M := by
    refine div_pos ?_ hηM
    have hηε : S.η ≤ ε / 2 := S.η_le.trans (min_le_left _ _)
    have hge : -S.η ≤ S.η * off.1 1 := by
      have := (abs_le.mp hoff1).1
      nlinarith [S.η_pos]
    linarith
  cases signPos <;> simp [swarmV5SealSymPushSheetA] at h1 <;> linarith

lemma swarmV5Seal_symCapB_framing_eq
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (u off : ClosedD2) (signPos : Bool) :
    S.sphere.framing (symCapBPoint u signPos, off) =
      M_B.framing (u, swarmV5SealSymPushSheetB S hε0 hηM off signPos) := by
  have hu := mem_closedBall_zero_iff.mp u.2
  have hsq2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_ge : 63 / 64 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hsqrt_gt : 7 / 8 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hge78 : 7 / 8 ≤ |(symCapBPoint u signPos).1 2| := by
    change 7 / 8 ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_pos (by linarith : 0 < Real.sqrt _)] <;> linarith
  have hax : symAxisB ((symCapBPoint u signPos).1 2) = 0 := by
    unfold symAxisB; rw [symB2_eq_one hge78]; ring
  have hB : symRadSqB (symCapBPoint u signPos).1 ≤ 1 / 64 := by
    unfold symRadSqB; rw [hax]
    change (u.1 0 / 8 - 0) ^ 2 + (u.1 1 / 8) ^ 2 ≤ 1 / 64; nlinarith
  rw [S.capB_agree _ _ hB, ← M_B.extMap_eq]
  congr 1
  have hsgn : symSignSmooth ((symCapBPoint u signPos).1 2) = if signPos then 1 else -1 := by
    rw [symSignSmooth_eq_symSign (by linarith)]
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact symSign_neg (by change -1 * Real.sqrt _ < 0; linarith)
    · simp only [↓reduceIte]
      exact symSign_pos (by change 0 < 1 * Real.sqrt _; linarith)
  have hcl : swarmClamp2D off.1 = off.1 := swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp off.2)
  unfold symCapArgB
  rw [hax, hcl, hsgn]
  ext i; fin_cases i
  · simp [symCapBPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [symCapBPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [handleToEuc4, euc2ProdToEuc4, swarmV5SealSymPushSheetB]
  · simp [handleToEuc4, euc2ProdToEuc4, swarmV5SealSymPushSheetB]

lemma swarmV5Seal_symCapA_framing_eq
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M) (u off : ClosedD2) (signPos : Bool) :
    S.sphere.framing (symCapAPoint u signPos, off) =
      M_A.framing (u, swarmV5SealSymPushSheetA S hε0 hηM off signPos) := by
  have hu := mem_closedBall_zero_iff.mp u.2
  have hsq2 : u.1 0 ^ 2 + u.1 1 ^ 2 ≤ 1 := by
    have h1 : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_ge : 63 / 64 ≤ 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hsqrt_gt : 7 / 8 < Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2) := by
    have h1 : (7 / 8 : ℝ) ^ 2 < (Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2)]
  have hge78 : 7 / 8 ≤ |(symCapAPoint u signPos).1 1| := by
    change 7 / 8 ≤ |(if signPos then (1 : ℝ) else -1) * Real.sqrt _|
    cases signPos <;> simp [abs_of_pos (by linarith : 0 < Real.sqrt _)] <;> linarith
  have hax : symAxisA ((symCapAPoint u signPos).1 1) = 0 := by
    unfold symAxisA; rw [symB2_eq_one hge78]; ring
  have hA : symRadSqA (symCapAPoint u signPos).1 ≤ 1 / 64 := by
    unfold symRadSqA; rw [hax]
    change (u.1 0 / 8 - 0) ^ 2 + (u.1 1 / 8) ^ 2 ≤ 1 / 64; nlinarith
  rw [S.capA_agree _ _ hA, ← M_A.extMap_eq]
  congr 1
  have hsgn : symSignSmooth ((symCapAPoint u signPos).1 1) = if signPos then 1 else -1 := by
    rw [symSignSmooth_eq_symSign (by linarith)]
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact symSign_neg (by change -1 * Real.sqrt _ < 0; linarith)
    · simp only [↓reduceIte]
      exact symSign_pos (by change 0 < 1 * Real.sqrt _; linarith)
  have hcl : swarmClamp2D off.1 = off.1 := swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp off.2)
  unfold symCapArgA
  rw [hax, hcl, hsgn]
  ext i; fin_cases i
  · simp [symCapAPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [symCapAPoint, handleToEuc4, euc2ProdToEuc4]; ring
  · simp [handleToEuc4, euc2ProdToEuc4, swarmV5SealSymPushSheetA]
  · simp [handleToEuc4, euc2ProdToEuc4, swarmV5SealSymPushSheetA]

/-- Helper: exact `fderiv` matrix determinant of a 2D map `Euc 2 → Euc 2` given explicit
partial derivatives on the two basis vectors. -/
private lemma swarmV5Seal_euc2_det_of_hasFDerivAt
    {τ : Euc 2 → Euc 2} {x : Euc 2} {d00 d01 d10 d11 : ℝ}
    (h0 : HasFDerivAt (fun z : Euc 2 => τ z 0)
      (d00 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + d01 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x)
    (h1 : HasFDerivAt (fun z : Euc 2 => τ z 1)
      (d10 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + d11 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x) :
    DifferentiableAt ℝ τ x ∧
    LinearMap.det (fderiv ℝ τ x).toLinearMap = d00 * d11 - d01 * d10 := by
  let L0 : Euc 2 →L[ℝ] ℝ :=
    d00 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + d01 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L1 : Euc 2 →L[ℝ] ℝ :=
    d10 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + d11 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 => ![L0, L1] i)
  have hpi : HasFDerivAt (fun z : Euc 2 => fun i : Fin 2 => τ z i)
      (ContinuousLinearMap.pi fun i : Fin 2 => ![L0, L1] i) x :=
    hasFDerivAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1
  have hτ : HasFDerivAt τ L x := by
    have heq : τ = fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => τ z i) := by
      funext z; ext i; rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  refine ⟨hτ.differentiableAt, ?_⟩
  rw [hτ.fderiv]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap =
      Matrix.of ![![d00, d01], ![d10, d11]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, L0, L1, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, hmat, Matrix.det_fin_two]
  simp

/-- **Exact Orientation Sign on Cap B (`swarmV5Seal_symCapB_sign_eq`)**:
`sign(S_p, β) = (+1 if signPos else -1) * sign(M_B(·, w), β)`! -/
theorem swarmV5Seal_symCapB_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (u off : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapBPoint u signPos
    let w : ClosedD2 := swarmV5SealSymPushSheetB S hε0 hηM off signPos
    manifoldTransverseSign4D orient
        (fun x : Euc 2 => S.sphere.extMap (sphereLocalParam4D p x, off.1)) β
        (sphereLocalCoord4D p) y =
      (if signPos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapBPoint u signPos
  set w : ClosedD2 := swarmV5SealSymPushSheetB S hε0 hηM off signPos
  let sFun : Euc 2 → ℝ := fun z => Real.sqrt (1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
  let σ : ℝ := if signPos then 1 else -1
  let τ : Euc 2 → Euc 2 := fun z =>
    WithLp.toLp 2 ![(z 0 / 8) / (1 + sFun z), σ * ((z 1 / 8) / (1 + sFun z))]
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
    have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_pos : 0 < 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hs_pos : 0 < sFun u.1 := Real.sqrt_pos.mpr hrad_pos
  have hp2_sgn : (0 ≤ p.1 2) ↔ signPos = true := by
    change 0 ≤ (if signPos then (1 : ℝ) else -1) * sFun u.1 ↔ signPos = true
    cases signPos <;> simp [hs_pos.le, not_le.mpr (neg_lt_zero.mpr hs_pos)]
  have hτ_u : τ u.1 = sphereLocalCoord4D p := by
    unfold sphereLocalCoord4D
    cases signPos
    · have hneg : ¬ (0 ≤ p.1 2) := by rw [hp2_sgn]; decide
      simp only [hneg, ↓reduceIte, τ, σ, Bool.false_eq_true, neg_one_mul]
      ext i; fin_cases i <;>
        simp [p, symCapBPoint, sFun]
    · have hpos : 0 ≤ p.1 2 := hp2_sgn.mpr rfl
      simp only [hpos, ↓reduceIte, τ, σ, one_mul]
      ext i; fin_cases i <;> simp [p, symCapBPoint, sFun]
  have hparam_eq : ∀ z : Euc 2, ‖z‖ < 1 →
      sphereLocalParam4D p (τ z) =
        WithLp.toLp 2 ![z 0 / 8, z 1 / 8, σ * sFun z] := fun z hz => by
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 < 1 := by
      have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hrz : 0 < 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2 := by nlinarith
    have hsz : 0 < sFun z := Real.sqrt_pos.mpr hrz
    have hsz_sq : sFun z ^ 2 = 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2 := Real.sq_sqrt hrz.le
    have h1s : 1 + sFun z ≠ 0 := by linarith
    have hden_eq : stereoDenom (WithLp.toLp 2 ![(z 0 / 8) / (1 + sFun z), (z 1 / 8) / (1 + sFun z)]) =
        2 / (1 + sFun z) := by
      unfold stereoDenom; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [h1s]; nlinarith [hsz_sq]
    unfold sphereLocalParam4D
    cases signPos
    · have hneg : ¬ (0 ≤ p.1 2) := by rw [hp2_sgn]; decide
      simp only [hneg, ↓reduceIte, sphereS2HemisphereMinusOriented, τ, σ, Bool.false_eq_true, neg_one_mul,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
      unfold sphereS2HemisphereMinus
      rw [hden_eq]
      ext i; fin_cases i
      · simp; field_simp [h1s]
      · simp; field_simp [h1s]
      · simp; field_simp [h1s]; nlinarith [hsz_sq]
    · have hpos : 0 ≤ p.1 2 := hp2_sgn.mpr rfl
      simp only [hpos, ↓reduceIte, τ, σ, one_mul]
      unfold sphereS2HemispherePlus
      rw [hden_eq]
      ext i; fin_cases i
      · simp; field_simp [h1s]
      · simp; field_simp [h1s]
      · simp; field_simp [h1s]; nlinarith [hsz_sq]
  have hev : (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) =ᶠ[𝓝 u.1]
      (fun x : Euc 2 => S.sphere.extMap (sphereLocalParam4D p x, off.1)) ∘ τ := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1)).mem_nhds
      (by simpa [Metric.mem_ball] using hu_lt)] with z hz
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    let uz : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr hz_lt.le⟩
    change M_B.extMap (handleToEuc4 (uz, w)) = S.sphere.extMap (sphereLocalParam4D p (τ z), off.1)
    rw [M_B.extMap_eq (uz, w), hparam_eq z hz_lt]
    change M_B.framing (uz, w) = S.sphere.extMap ((symCapBPoint uz signPos).1, off.1)
    rw [S.sphere.extMap_eq (symCapBPoint uz signPos) off]
    exact (swarmV5Seal_symCapB_framing_eq S hε0 hηM uz off signPos).symm
  -- Compute exact `fderiv ℝ τ u.1` and its determinant `σ / (64 * s * (1 + s)^2)`
  set a := u.1 0 / 8
  set b := u.1 1 / 8
  set s := sFun u.1
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_ne : 1 + s ≠ 0 := h1s_pos.ne'
  have hs_sq : s ^ 2 = 1 - a ^ 2 - b ^ 2 := Real.sq_sqrt hrad_pos.le
  let e0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have ha_fd : HasFDerivAt (fun z : Euc 2 => z 0 / 8) ((1 / 8 : ℝ) • e0) u.1 :=
    ((e0.hasFDerivAt (x := u.1)).const_mul (1 / 8 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by change z 0 / 8 = (1 / 8 : ℝ) * z 0; ring)
  have hb_fd : HasFDerivAt (fun z : Euc 2 => z 1 / 8) ((1 / 8 : ℝ) • e1) u.1 :=
    ((e1.hasFDerivAt (x := u.1)).const_mul (1 / 8 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by change z 1 / 8 = (1 / 8 : ℝ) * z 1; ring)
  have hrad_fd : HasFDerivAt (fun z : Euc 2 => 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
      ((-a / 4) • e0 + (-b / 4) • e1) u.1 := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) u.1).sub (ha_fd.pow 2)).sub (hb_fd.pow 2)
    have hL : (0 - ((2 : ℕ) • (u.1 0 / 8) ^ (2 - 1)) • ((1 / 8 : ℝ) • e0) -
        ((2 : ℕ) • (u.1 1 / 8) ^ (2 - 1)) • ((1 / 8 : ℝ) • e1)) =
        (-a / 4) • e0 + (-b / 4) • e1 := by
      ext v
      simp only [sub_apply, zero_apply, smul_apply, add_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      change 0 - 2 * a * ((1 / 8) * e0 v) - 2 * b * ((1 / 8) * e1 v) =
        (-a / 4) * e0 v + (-b / 4) * e1 v
      ring
    rw [hL] at h1; exact h1
  have hs_fd : HasFDerivAt sFun ((-a / (8 * s)) • e0 + (-b / (8 * s)) • e1) u.1 := by
    have h1 := (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt u.1 hrad_fd
    have hL : (1 / (2 * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2))) •
        ((-a / 4) • e0 + (-b / 4) • e1) =
        (-a / (8 * s)) • e0 + (-b / (8 * s)) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      change (1 / (2 * s)) * ((-a / 4) * e0 v + (-b / 4) * e1 v) =
        (-a / (8 * s)) * e0 v + (-b / (8 * s)) * e1 v
      field_simp [hs_ne]; ring
    rw [hL] at h1; exact h1
  have h1s_fd : HasFDerivAt (fun z : Euc 2 => 1 + sFun z) ((-a / (8 * s)) • e0 + (-b / (8 * s)) • e1) u.1 := by
    have h1 := (hasFDerivAt_const (1 : ℝ) u.1).add hs_fd
    rw [zero_add] at h1; exact h1
  have hinv_fd : HasFDerivAt (fun z : Euc 2 => (1 + sFun z)⁻¹)
      ((a / (8 * s * (1 + s) ^ 2)) • e0 + (b / (8 * s * (1 + s) ^ 2)) • e1) u.1 := by
    have h1 := (hasDerivAt_inv h1s_ne).comp_hasFDerivAt u.1 h1s_fd
    have hL' : (-((1 + sFun u.1) ^ 2)⁻¹) • ((-a / (8 * s)) • e0 + (-b / (8 * s)) • e1) =
        (a / (8 * s * (1 + s) ^ 2)) • e0 + (b / (8 * s * (1 + s) ^ 2)) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      change (-((1 + s) ^ 2)⁻¹) * ((-a / (8 * s)) * e0 v + (-b / (8 * s)) * e1 v) = _
      field_simp [hs_ne, h1s_ne]; ring
    rw [hL'] at h1; exact h1
  have hτ0_fd : HasFDerivAt (fun z : Euc 2 => τ z 0)
      (((s + 1 - b ^ 2) / (8 * s * (1 + s) ^ 2)) • e0 + (a * b / (8 * s * (1 + s) ^ 2)) • e1) u.1 := by
    have h1 := (ha_fd.mul hinv_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by
        change (z 0 / 8) / (1 + sFun z) = (z 0 / 8) * (1 + sFun z)⁻¹; rw [div_eq_mul_inv])
    have hL : a • ((a / (8 * s * (1 + s) ^ 2)) • e0 + (b / (8 * s * (1 + s) ^ 2)) • e1) +
        (1 + s)⁻¹ • ((1 / 8 : ℝ) • e0) =
        ((s + 1 - b ^ 2) / (8 * s * (1 + s) ^ 2)) • e0 + (a * b / (8 * s * (1 + s) ^ 2)) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      field_simp [hs_ne, h1s_ne]; linear_combination e0 v * hs_sq
    rw [show u.1 0 / 8 = a from rfl, show 1 + sFun u.1 = 1 + s from rfl, hL] at h1; exact h1
  have hτ1_fd : HasFDerivAt (fun z : Euc 2 => τ z 1)
      ((σ * (a * b / (8 * s * (1 + s) ^ 2))) • e0 + (σ * ((s + 1 - a ^ 2) / (8 * s * (1 + s) ^ 2))) • e1) u.1 := by
    have h1 := ((hb_fd.mul hinv_fd).const_mul σ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by
        change σ * ((z 1 / 8) / (1 + sFun z)) = σ * ((z 1 / 8) * (1 + sFun z)⁻¹); rw [div_eq_mul_inv])
    have hL : σ • (b • ((a / (8 * s * (1 + s) ^ 2)) • e0 + (b / (8 * s * (1 + s) ^ 2)) • e1) +
        (1 + s)⁻¹ • ((1 / 8 : ℝ) • e1)) =
        (σ * (a * b / (8 * s * (1 + s) ^ 2))) • e0 + (σ * ((s + 1 - a ^ 2) / (8 * s * (1 + s) ^ 2))) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      field_simp [hs_ne, h1s_ne]; linear_combination σ * e1 v * hs_sq
    rw [show u.1 1 / 8 = b from rfl, show 1 + sFun u.1 = 1 + s from rfl, hL] at h1; exact h1
  obtain ⟨hτ_diff, hdet_eq⟩ := swarmV5Seal_euc2_det_of_hasFDerivAt hτ0_fd hτ1_fd
  have hdet_val : LinearMap.det (fderiv ℝ τ u.1).toLinearMap = σ / (64 * s * (1 + s) ^ 2) := by
    have hpoly : (s + 1 - b ^ 2) * (s + 1 - a ^ 2) - b ^ 2 * a ^ 2 = s * (1 + s) ^ 2 := by
      nlinarith [hs_sq]
    rw [hdet_eq]; field_simp [hs_ne, h1s_ne]
    linear_combination 64 * σ * hpoly
  have hden_pos : 0 < 64 * s * (1 + s) ^ 2 := by positivity
  have hdet_ne : LinearMap.det (fderiv ℝ τ u.1).toLinearMap ≠ 0 := by
    rw [hdet_val]; apply div_ne_zero _ hden_pos.ne'; cases signPos <;> norm_num [σ]
  have hdet_sgn : (if 0 < LinearMap.det (fderiv ℝ τ u.1).toLinearMap then (1 : ℤ) else -1) =
      if signPos then 1 else -1 := by
    rw [hdet_val]; cases signPos
    · simp only [σ, Bool.false_eq_true, ↓reduceIte]
      have hneg : ¬ (0 < (-1 : ℝ) / (64 * s * (1 + s) ^ 2)) :=
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le)
      simp only [hneg, ↓reduceIte]
    · simp only [σ, ↓reduceIte]
      have hpos : 0 < (1 : ℝ) / (64 * s * (1 + s) ^ 2) := div_pos zero_lt_one hden_pos
      simp only [hpos, ↓reduceIte]
  let α : Euc 2 → M := fun x => S.sphere.extMap (sphereLocalParam4D p x, off.1)
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    S.sphere.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D p).prodMk contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (τ u.1)) ∘ α) (τ u.1) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (τ u.1))).open_source.mem_nhds (mem_chart_source _ _))).comp
        (τ u.1) hα_sm.contMDiffAt)).differentiableAt (by simp)
  have hcongr : manifoldTransverseSign4D orient (fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y =
      manifoldTransverseSign4D orient (α ∘ τ) β u.1 y := by
    have hev' : (fun x : Euc 2 => M_B.extMap (euc2ProdToEuc4 (x, w.1))) =ᶠ[𝓝 u.1] α ∘ τ := hev
    have hpt : M_B.extMap (euc2ProdToEuc4 (u.1, w.1)) = α (τ u.1) := hev'.eq_of_nhds
    unfold manifoldTransverseSign4D; dsimp only
    rw [hpt]
    unfold transverseSign
    have hfd : fderiv ℝ (chartAt Euc4 (α (τ u.1)) ∘ fun x => M_B.extMap (euc2ProdToEuc4 (x, w.1))) u.1 =
        fderiv ℝ (chartAt Euc4 (α (τ u.1)) ∘ (α ∘ τ)) u.1 :=
      (hev'.fun_comp (chartAt Euc4 (α (τ u.1)))).fderiv_eq
    simp only [transverseDiffMap, hfd]; rfl
  have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := α) (β := β) (h := τ)
    hα_diff hτ_diff hdet_ne (y := y)
  rw [← hcongr, hdet_sgn, hτ_u] at hcomp
  rw [hcomp]
  cases signPos <;> simp [α]

/-- **Exact Orientation Sign on Cap A (`swarmV5Seal_symCapA_sign_eq`)**:
`sign(S_p, β) = (-1 if signPos else +1) * sign(M_A(·, w), β)` (uniform across BOTH `u.1 1 ≥ 0` and `u.1 1 < 0`!)! -/
theorem swarmV5Seal_symCapA_sign_eq
    (orient : SmoothOrientation4D M)
    {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (hε0 : 0 < ε) (hηM : 0 < η_M)
    (u off : ClosedD2) (hu_lt : ‖(u : Euc 2)‖ < 1) (signPos : Bool)
    (β : Euc 2 → M) (y : Euc 2) :
    let p : SphereS2 := symCapAPoint u signPos
    let w : ClosedD2 := swarmV5SealSymPushSheetA S hε0 hηM off signPos
    manifoldTransverseSign4D orient
        (fun x : Euc 2 => S.sphere.extMap (sphereLocalParam4D p x, off.1)) β
        (sphereLocalCoord4D p) y =
      (if signPos then (-1 : ℤ) else 1) *
        manifoldTransverseSign4D orient
          (fun x : Euc 2 => M_A.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y := by
  dsimp only
  set p : SphereS2 := symCapAPoint u signPos
  set w : ClosedD2 := swarmV5SealSymPushSheetA S hε0 hηM off signPos
  let sFun : Euc 2 → ℝ := fun z => Real.sqrt (1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
  let σ : ℝ := if signPos then 1 else -1
  let hemiSign : ℝ := if 0 ≤ p.1 2 then 1 else -1
  let τ : Euc 2 → Euc 2 := fun z =>
    WithLp.toLp 2 ![(z 0 / 8) / (1 + hemiSign * (z 1 / 8)),
      hemiSign * σ * sFun z / (1 + hemiSign * (z 1 / 8))]
  have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 < 1 := by
    have h1 : ‖u.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg u.1]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have hrad_pos : 0 < 1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2 := by nlinarith
  have hs_pos : 0 < sFun u.1 := Real.sqrt_pos.mpr hrad_pos
  have hτ_u : τ u.1 = sphereLocalCoord4D p := by
    unfold sphereLocalCoord4D
    by_cases h0 : 0 ≤ p.1 2
    · simp only [h0, ↓reduceIte, τ, hemiSign, one_mul]
      ext i; fin_cases i <;> simp [p, symCapAPoint, sFun, σ]
    · simp only [h0, ↓reduceIte, τ, hemiSign, neg_one_mul]
      ext i; fin_cases i
      · simp [p, symCapAPoint, sub_eq_add_neg]
      · simp [p, symCapAPoint, sFun, σ, sub_eq_add_neg]; ring
  have hparam_eq : ∀ z : Euc 2, ‖z‖ < 1 →
      sphereLocalParam4D p (τ z) =
        WithLp.toLp 2 ![z 0 / 8, σ * sFun z, z 1 / 8] := fun z hz => by
    have hz_sq : z 0 ^ 2 + z 1 ^ 2 < 1 := by
      have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    have hrz : 0 < 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2 := by nlinarith
    have hsz_sq : sFun z ^ 2 = 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2 := Real.sq_sqrt hrz.le
    have hz1_abs : |z 1| < 1 := by
      have : z 1 ^ 2 < 1 := by nlinarith [sq_nonneg (z 0)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (z 1)]
    have hσ2 : σ ^ 2 = 1 := by cases signPos <;> norm_num [σ]
    unfold sphereLocalParam4D
    by_cases h0 : 0 ≤ p.1 2
    · have h1b : 1 + z 1 / 8 ≠ 0 := by linarith [(abs_lt.mp hz1_abs).1]
      have h8b : 8 + z 1 ≠ 0 := by linarith [(abs_lt.mp hz1_abs).1]
      simp only [h0, ↓reduceIte, τ, hemiSign, one_mul]
      have hden_eq : stereoDenom (WithLp.toLp 2 ![(z 0 / 8) / (1 + z 1 / 8), σ * sFun z / (1 + z 1 / 8)]) =
          2 / (1 + z 1 / 8) := by
        unfold stereoDenom; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [h1b, h8b]; rw [hσ2, hsz_sq]; ring
      unfold sphereS2HemispherePlus
      rw [hden_eq]
      ext i; fin_cases i
      · simp; field_simp [h1b, h8b]
      · simp; field_simp [h1b, h8b]
      · simp; field_simp [h1b, h8b]; rw [hσ2, hsz_sq]; ring
    · have h1b : 1 - z 1 / 8 ≠ 0 := by linarith [(abs_lt.mp hz1_abs).2]
      have h8b : 8 - z 1 ≠ 0 := by linarith [(abs_lt.mp hz1_abs).2]
      simp only [h0, ↓reduceIte, sphereS2HemisphereMinusOriented, τ, hemiSign, neg_one_mul,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have harg : (WithLp.toLp 2 ![(z 0 / 8) / (1 + -(z 1 / 8)), -(-σ * sFun z / (1 + -(z 1 / 8)))] : Euc 2) =
          WithLp.toLp 2 ![(z 0 / 8) / (1 - z 1 / 8), σ * sFun z / (1 - z 1 / 8)] := by
        ext i; fin_cases i
        · simp [sub_eq_add_neg]
        · simp [sub_eq_add_neg, neg_mul, neg_div]
      rw [harg]
      have hden_eq : stereoDenom (WithLp.toLp 2 ![(z 0 / 8) / (1 - z 1 / 8), σ * sFun z / (1 - z 1 / 8)]) =
          2 / (1 - z 1 / 8) := by
        unfold stereoDenom; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [h1b, h8b]; rw [hσ2, hsz_sq]; ring
      unfold sphereS2HemisphereMinus
      rw [hden_eq]
      ext i; fin_cases i
      · simp; field_simp [h1b, h8b]
      · simp; field_simp [h1b, h8b]
      · simp; field_simp [h1b, h8b]; rw [hσ2, hsz_sq]; ring
  have hev : (fun x : Euc 2 => M_A.extMap (euc2ProdToEuc4 (x, w.1))) =ᶠ[𝓝 u.1]
      (fun x : Euc 2 => S.sphere.extMap (sphereLocalParam4D p x, off.1)) ∘ τ := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1)).mem_nhds
      (by simpa [Metric.mem_ball] using hu_lt)] with z hz
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    let uz : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr hz_lt.le⟩
    change M_A.extMap (handleToEuc4 (uz, w)) = S.sphere.extMap (sphereLocalParam4D p (τ z), off.1)
    rw [M_A.extMap_eq (uz, w), hparam_eq z hz_lt]
    change M_A.framing (uz, w) = S.sphere.extMap ((symCapAPoint uz signPos).1, off.1)
    rw [S.sphere.extMap_eq (symCapAPoint uz signPos) off]
    exact (swarmV5Seal_symCapA_framing_eq S hε0 hηM uz off signPos).symm
  set a := u.1 0 / 8
  set b := u.1 1 / 8
  set s := sFun u.1
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hb_abs : |b| < 1 / 8 := by
    have : u.1 1 ^ 2 < 1 := by nlinarith [sq_nonneg (u.1 0)]
    have h1 : |u.1 1| < 1 := by rw [← sq_abs] at this; nlinarith [abs_nonneg (u.1 1)]
    dsimp only [b]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hD_pos : 0 < 1 + hemiSign * b := by
    dsimp only [hemiSign]; split_ifs <;> linarith [(abs_lt.mp hb_abs).1, (abs_lt.mp hb_abs).2]
  have hD_ne : 1 + hemiSign * b ≠ 0 := hD_pos.ne'
  have hs_sq : s ^ 2 = 1 - a ^ 2 - b ^ 2 := Real.sq_sqrt hrad_pos.le
  have hh2 : hemiSign ^ 2 = 1 := by dsimp only [hemiSign]; split_ifs <;> norm_num
  let e0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have ha_fd : HasFDerivAt (fun z : Euc 2 => z 0 / 8) ((1 / 8 : ℝ) • e0) u.1 :=
    ((e0.hasFDerivAt (x := u.1)).const_mul (1 / 8 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by change z 0 / 8 = (1 / 8 : ℝ) * z 0; ring)
  have hb_fd : HasFDerivAt (fun z : Euc 2 => z 1 / 8) ((1 / 8 : ℝ) • e1) u.1 :=
    ((e1.hasFDerivAt (x := u.1)).const_mul (1 / 8 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by change z 1 / 8 = (1 / 8 : ℝ) * z 1; ring)
  have hD_fd : HasFDerivAt (fun z : Euc 2 => 1 + hemiSign * (z 1 / 8)) ((hemiSign / 8) • e1) u.1 := by
    have h1 := (hasFDerivAt_const (1 : ℝ) u.1).add (hb_fd.const_mul hemiSign)
    have hL : (0 + hemiSign • ((1 / 8 : ℝ) • e1)) = (hemiSign / 8) • e1 := by
      ext v; simp [e1]; ring
    rw [hL] at h1; exact h1
  have hDinv_fd : HasFDerivAt (fun z : Euc 2 => (1 + hemiSign * (z 1 / 8))⁻¹)
      ((-(hemiSign) / (8 * (1 + hemiSign * b) ^ 2)) • e1) u.1 := by
    have h1 := (hasDerivAt_inv hD_ne).comp_hasFDerivAt u.1 hD_fd
    have hL' : (-((1 + hemiSign * (u.1 1 / 8)) ^ 2)⁻¹) • ((hemiSign / 8) • e1) =
        (-(hemiSign) / (8 * (1 + hemiSign * b) ^ 2)) • e1 := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      change (-((1 + hemiSign * b) ^ 2)⁻¹) * ((hemiSign / 8) * e1 v) = _
      field_simp [hD_ne]
    rw [hL'] at h1; exact h1
  have hrad_fd : HasFDerivAt (fun z : Euc 2 => 1 - (z 0 / 8) ^ 2 - (z 1 / 8) ^ 2)
      ((-a / 4) • e0 + (-b / 4) • e1) u.1 := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) u.1).sub (ha_fd.pow 2)).sub (hb_fd.pow 2)
    have hL : (0 - ((2 : ℕ) • (u.1 0 / 8) ^ (2 - 1)) • ((1 / 8 : ℝ) • e0) -
        ((2 : ℕ) • (u.1 1 / 8) ^ (2 - 1)) • ((1 / 8 : ℝ) • e1)) =
        (-a / 4) • e0 + (-b / 4) • e1 := by
      ext v
      simp only [sub_apply, zero_apply, smul_apply, add_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      change 0 - 2 * a * ((1 / 8) * e0 v) - 2 * b * ((1 / 8) * e1 v) =
        (-a / 4) * e0 v + (-b / 4) * e1 v
      ring
    rw [hL] at h1; exact h1
  have hs_fd : HasFDerivAt sFun ((-a / (8 * s)) • e0 + (-b / (8 * s)) • e1) u.1 := by
    have h1 := (Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt u.1 hrad_fd
    have hL : (1 / (2 * Real.sqrt (1 - (u.1 0 / 8) ^ 2 - (u.1 1 / 8) ^ 2))) •
        ((-a / 4) • e0 + (-b / 4) • e1) =
        (-a / (8 * s)) • e0 + (-b / (8 * s)) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      change (1 / (2 * s)) * ((-a / 4) * e0 v + (-b / 4) * e1 v) =
        (-a / (8 * s)) * e0 v + (-b / (8 * s)) * e1 v
      field_simp [hs_ne]; ring
    rw [hL] at h1; exact h1
  have hτ0_fd : HasFDerivAt (fun z : Euc 2 => τ z 0)
      ((1 / (8 * (1 + hemiSign * b))) • e0 + (-(hemiSign * a) / (8 * (1 + hemiSign * b) ^ 2)) • e1) u.1 := by
    have h1 := (ha_fd.mul hDinv_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by
        change (z 0 / 8) / (1 + hemiSign * (z 1 / 8)) = (z 0 / 8) * (1 + hemiSign * (z 1 / 8))⁻¹
        rw [div_eq_mul_inv])
    have hL : a • ((-(hemiSign) / (8 * (1 + hemiSign * b) ^ 2)) • e1) +
        (1 + hemiSign * b)⁻¹ • ((1 / 8 : ℝ) • e0) =
        (1 / (8 * (1 + hemiSign * b))) • e0 + (-(hemiSign * a) / (8 * (1 + hemiSign * b) ^ 2)) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      field_simp [hD_ne]; ring
    rw [show u.1 0 / 8 = a from rfl, show 1 + hemiSign * (u.1 1 / 8) = 1 + hemiSign * b from rfl, hL] at h1
    exact h1
  have hτ1_fd : HasFDerivAt (fun z : Euc 2 => τ z 1)
      ((-(hemiSign * σ * a) / (8 * s * (1 + hemiSign * b))) • e0 +
        (-(σ * (1 + hemiSign * b - a ^ 2)) / (8 * s * (1 + hemiSign * b) ^ 2)) • e1) u.1 := by
    have hnum_fd : HasFDerivAt (fun z : Euc 2 => hemiSign * σ * sFun z)
        ((hemiSign * σ) • ((-a / (8 * s)) • e0 + (-b / (8 * s)) • e1)) u.1 :=
      hs_fd.const_mul (hemiSign * σ)
    have h1 := (hnum_fd.mul hDinv_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by
        change hemiSign * σ * sFun z / (1 + hemiSign * (z 1 / 8)) =
          (hemiSign * σ * sFun z) * (1 + hemiSign * (z 1 / 8))⁻¹
        rw [div_eq_mul_inv])
    have hL : (hemiSign * σ * s) • ((-(hemiSign) / (8 * (1 + hemiSign * b) ^ 2)) • e1) +
        (1 + hemiSign * b)⁻¹ • ((hemiSign * σ) • ((-a / (8 * s)) • e0 + (-b / (8 * s)) • e1)) =
        (-(hemiSign * σ * a) / (8 * s * (1 + hemiSign * b))) • e0 +
          (-(σ * (1 + hemiSign * b - a ^ 2)) / (8 * s * (1 + hemiSign * b) ^ 2)) • e1 := by
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul]
      field_simp [hs_ne, hD_ne]
      have he1_id : -(hemiSign ^ 2 * σ * s ^ 2) + hemiSign * σ * (-b) * (1 + hemiSign * b) =
          -(σ * (1 + hemiSign * b - a ^ 2)) := by
        linear_combination -σ * s ^ 2 * hh2 - σ * hs_sq - σ * b ^ 2 * hh2
      linear_combination e1 v * he1_id
    rw [show sFun u.1 = s from rfl, show 1 + hemiSign * (u.1 1 / 8) = 1 + hemiSign * b from rfl, hL] at h1
    exact h1
  obtain ⟨hτ_diff, hdet_eq⟩ := swarmV5Seal_euc2_det_of_hasFDerivAt hτ0_fd hτ1_fd
  have hdet_val : LinearMap.det (fderiv ℝ τ u.1).toLinearMap = -σ / (64 * s * (1 + hemiSign * b) ^ 2) := by
    rw [hdet_eq]; field_simp [hs_ne, hD_ne]
    linear_combination -64 * σ * a ^ 2 * hh2
  have hden_pos : 0 < 64 * s * (1 + hemiSign * b) ^ 2 := by positivity
  have hdet_ne : LinearMap.det (fderiv ℝ τ u.1).toLinearMap ≠ 0 := by
    rw [hdet_val]; apply div_ne_zero _ hden_pos.ne'; cases signPos <;> norm_num [σ]
  have hdet_sgn : (if 0 < LinearMap.det (fderiv ℝ τ u.1).toLinearMap then (1 : ℤ) else -1) =
      if signPos then -1 else 1 := by
    rw [hdet_val]; cases signPos
    · simp only [σ, Bool.false_eq_true, ↓reduceIte, neg_neg]
      have hpos : 0 < (1 : ℝ) / (64 * s * (1 + hemiSign * b) ^ 2) := div_pos zero_lt_one hden_pos
      simp only [hpos, ↓reduceIte]
    · simp only [σ, ↓reduceIte]
      have hneg : ¬ (0 < (-1 : ℝ) / (64 * s * (1 + hemiSign * b) ^ 2)) :=
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le)
      simp only [hneg, ↓reduceIte]
  let α : Euc 2 → M := fun x => S.sphere.extMap (sphereLocalParam4D p x, off.1)
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    S.sphere.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D p).prodMk contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (τ u.1)) ∘ α) (τ u.1) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (τ u.1))).open_source.mem_nhds (mem_chart_source _ _))).comp
        (τ u.1) hα_sm.contMDiffAt)).differentiableAt (by simp)
  have hcongr : manifoldTransverseSign4D orient (fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))) β u.1 y =
      manifoldTransverseSign4D orient (α ∘ τ) β u.1 y := by
    have hev' : (fun x : Euc 2 => M_A.extMap (euc2ProdToEuc4 (x, w.1))) =ᶠ[𝓝 u.1] α ∘ τ := hev
    have hpt : M_A.extMap (euc2ProdToEuc4 (u.1, w.1)) = α (τ u.1) := hev'.eq_of_nhds
    unfold manifoldTransverseSign4D; dsimp only
    rw [hpt]
    unfold transverseSign
    have hfd : fderiv ℝ (chartAt Euc4 (α (τ u.1)) ∘ fun x => M_A.extMap (euc2ProdToEuc4 (x, w.1))) u.1 =
        fderiv ℝ (chartAt Euc4 (α (τ u.1)) ∘ (α ∘ τ)) u.1 :=
      (hev'.fun_comp (chartAt Euc4 (α (τ u.1)))).fderiv_eq
    simp only [transverseDiffMap, hfd]; rfl
  have hcomp := manifoldTransverseSign4D_comp_diffeo_left orient (α := α) (β := β) (h := τ)
    hα_diff hτ_diff hdet_ne (y := y)
  rw [← hcongr, hdet_sgn, hτ_u] at hcomp
  rw [hcomp]
  cases signPos <;> simp [α]

end SymPushSheetsManifold

end StereoSegAndSymPushSheets

/-! ## Section 3: Black-Box Generalized Pushoff Ribbon Homotopies (`±M_B` and `±M_A`) -/

section PushoffRibbonHomotopies

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def swarmV5SealSegHomotopyCast {X : Type*} [TopologicalSpace X]
    {a b a' b' : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X a b) (ha : a = a') (hb : b = b') :
    SwarmW09BSegHomotopy X a' b' where
  toContinuousMap := H.toContinuousMap
  top_eq t := (H.top_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p t) ha)
  bot_eq t := (H.bot_eq t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p t) hb)
  left_eq s := (H.left_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p swarmUnitI0) ha)
  right_eq s := (H.right_eq s).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, X) => p swarmUnitI1) ha)

/-- West meridian semicircle `t ↦ (-sin(πt), 0, cos(πt))` on `SphereS2` from `(0, 0, 1)` to `(0, 0, -1)`. -/
private def swarmV5SealWestArcB : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
  ⟨fun t => ⟨WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), 0, Real.cos (Real.pi * t.1)], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), 0, Real.cos (Real.pi * t.1)] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.norm_eq_abs, abs_neg, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        exact Real.sin_sq_add_cos_sq _
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), 0, Real.cos (Real.pi * t.1)] : Euc 3)]⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc0 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => -Real.sin (Real.pi * t.1)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)).neg
    have hc2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => Real.cos (Real.pi * t.1)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    have heq : (fun t : Set.Icc (0 : ℝ) 1 => (WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), 0, Real.cos (Real.pi * t.1)] : Euc 3)) =
        fun t => WithLp.toLp 2 (fun i : Fin 3 => ![fun t : Set.Icc (0 : ℝ) 1 => -Real.sin (Real.pi * t.1),
          fun _ => (0 : ℝ), fun t : Set.Icc (0 : ℝ) 1 => Real.cos (Real.pi * t.1)] i t) := by
      funext t; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i; exact hc0; exact continuous_const; exact hc2)⟩

/-- West meridian semicircle `t ↦ (-sin(πt), cos(πt), 0)` on `SphereS2` from `(0, 1, 0)` to `(0, -1, 0)`. -/
private def swarmV5SealWestArcA : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
  ⟨fun t => ⟨WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), Real.cos (Real.pi * t.1), 0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), Real.cos (Real.pi * t.1), 0] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.norm_eq_abs, abs_neg, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        exact Real.sin_sq_add_cos_sq _
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), Real.cos (Real.pi * t.1), 0] : Euc 3)]⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc0 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => -Real.sin (Real.pi * t.1)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)).neg
    have hc1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 => Real.cos (Real.pi * t.1)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    have heq : (fun t : Set.Icc (0 : ℝ) 1 => (WithLp.toLp 2 ![-Real.sin (Real.pi * t.1), Real.cos (Real.pi * t.1), 0] : Euc 3)) =
        fun t => WithLp.toLp 2 (fun i : Fin 3 => ![fun t : Set.Icc (0 : ℝ) 1 => -Real.sin (Real.pi * t.1),
          fun t : Set.Icc (0 : ℝ) 1 => Real.cos (Real.pi * t.1), fun _ => (0 : ℝ)] i t) := by
      funext t; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i; exact hc0; exact hc1; exact continuous_const)⟩

private def swarmV5SealD2Zero : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩

private def swarmV5SealD2E0 : ClosedD2 :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩

private lemma swarmV5Seal_closedD2Seg_zero_e0_coord0 (t : Set.Icc (0 : ℝ) 1) :
    (closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2).1 0 = t.1 := by
  change ((1 - t.1) • (0 : Euc 2) + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) 0 = t.1
  simp

/-- **Generalized Pushoff Ribbon Homotopy on `±M_B` (`swarmV5Seal_sym_pushoff_ribbonB_homotopy`)**:
Black-box lift of `Part1D`'s `swarmW13_sym_ribbonB_homotopy` to ANY constant pushoff `off : ClosedD2`,
ANY excised pole `u_exc : SphereS2` (`1/2 < u_exc.1 0`), ANY endpoints `u₁p, u₁m : ClosedD2`, and ANY
target path `γ₂` equipped with a local fiber homotopy `H_fib` on `M_B.framing`! -/
theorem swarmV5Seal_sym_pushoff_ribbonB_homotopy
    {r : M → HalfLine} {η : ControlRadius} {Obs K : Set M}
    {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (off : ClosedD2) {u_exc : SphereS2} (hu_exc : 1 / 2 < u_exc.1 0)
    {u₁p u₁m : ClosedD2}
    (u_f : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hu_f_ne : ∀ t, u_f t ≠ u_exc)
    (hu_f_0 : u_f swarmUnitI0 = symCapBPoint u₁p true)
    (hu_f_1 : u_f swarmUnitI1 = symCapBPoint u₁m false)
    {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      (M_B.framing.comp ((closedD2SegPath u₁p u₁m).prodMk
        (closedD2SegPath (swarmV5SealSymPushSheetB S hε0 hηM off true)
          (swarmV5SealSymPushSheetB S hε0 hηM off false))))
      γ₂)
    (hAvoid_S : Disjoint (Set.range S.sphere.framing) Obs)
    (hAvoid_MB : Disjoint (Set.range M_B.framing) Obs)
    (hAvoid_rib : Disjoint (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32}) Obs)
    (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
    (hSmall_all : HasControlDiameter r η
      (Set.range S.sphere.framing ∪ Set.range M_B.framing ∪
        (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32}) ∪
        Set.range H_fib.toContinuousMap)) :
    ∃ H : SwarmW09BSegHomotopy M
        (S.sphere.framing.comp (u_f.prodMk (ContinuousMap.const _ off))) γ₂,
      Disjoint (Set.range H.toContinuousMap) Obs ∧
      HasControlDiameter r η (Set.range H.toContinuousMap) := by
  let a0 := swarmV5SealD2Zero
  let w0p := symSheetOffset hε0 hηM hεM true
  let w0m := symSheetOffset hε0 hηM hεM false
  let w1p := swarmV5SealSymPushSheetB S hε0 hηM off true
  let w1m := swarmV5SealSymPushSheetB S hε0 hηM off false
  -- Step 1: Build the 3-piece path `(u_alt, v_alt)` in `(SphereS2 \ {u_exc}) × ClosedD2`
  let α₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath u₁p a0
  let β₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath off a0
  let u_leg1 : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapBPoint (α₁ t) true, (continuous_symCapBPoint true).comp α₁.continuous⟩
  let α₃ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath a0 u₁m
  let β₃ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath a0 off
  let u_leg3 : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapBPoint (α₃ t) false, (continuous_symCapBPoint false).comp α₃.continuous⟩
  have hcap_ne_exc : ∀ (u : ClosedD2) (b : Bool), symCapBPoint u b ≠ u_exc := fun u b h => by
    have h0 : u.1 0 / 8 = u_exc.1 0 := by simpa [symCapBPoint] using congrArg (fun q : SphereS2 => q.1 0) h
    have hu : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
    linarith [(abs_le.mp hu).2]
  have hwest_0 : swarmV5SealWestArcB swarmUnitI0 = symCapBPoint a0 true := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [swarmV5SealWestArcB, swarmUnitI0, symCapBPoint, a0, swarmV5SealD2Zero]
  have hwest_1 : swarmV5SealWestArcB swarmUnitI1 = symCapBPoint a0 false := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [swarmV5SealWestArcB, swarmUnitI1, symCapBPoint, a0, swarmV5SealD2Zero]
  have hwest_ne_hit : ∀ t : Set.Icc (0 : ℝ) 1, swarmV5SealWestArcB t ≠ symHitPole := fun t h => by
    have h0 : -Real.sin (Real.pi * t.1) = 1 := by
      simpa [swarmV5SealWestArcB, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) h
    have hs : 0 ≤ Real.sin (Real.pi * t.1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [Real.pi_pos, t.2.2])
    linarith
  have hwest_ne_exc : ∀ t : Set.Icc (0 : ℝ) 1, swarmV5SealWestArcB t ≠ u_exc := fun t h => by
    have h0 : -Real.sin (Real.pi * t.1) = u_exc.1 0 := by
      simpa [swarmV5SealWestArcB] using congrArg (fun q : SphereS2 => q.1 0) h
    have hs : 0 ≤ Real.sin (Real.pi * t.1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [Real.pi_pos, t.2.2])
    linarith
  have hj_u23 : swarmV5SealWestArcB swarmUnitI1 = u_leg3 swarmUnitI0 := by
    change _ = symCapBPoint (α₃ swarmUnitI0) false; rw [closedD2SegPath_zero, hwest_1]
  have hj_v23 : (ContinuousMap.const (Set.Icc (0 : ℝ) 1) a0) swarmUnitI1 = β₃ swarmUnitI0 := by
    rw [ContinuousMap.const_apply, closedD2SegPath_zero]
  let u_23 : C(Set.Icc (0 : ℝ) 1, SphereS2) := swarmPathConcat swarmV5SealWestArcB u_leg3 hj_u23
  let v_23 : C(Set.Icc (0 : ℝ) 1, ClosedD2) := swarmPathConcat (ContinuousMap.const _ a0) β₃ hj_v23
  have hj_u12 : u_leg1 swarmUnitI1 = u_23 swarmUnitI0 := by
    rw [swarmPathConcat_zero]; change symCapBPoint (α₁ swarmUnitI1) true = _
    rw [closedD2SegPath_one, hwest_0]
  have hj_v12 : β₁ swarmUnitI1 = v_23 swarmUnitI0 := by
    rw [swarmPathConcat_zero, closedD2SegPath_one]; rfl
  let u_alt : C(Set.Icc (0 : ℝ) 1, SphereS2) := swarmPathConcat u_leg1 u_23 hj_u12
  let v_alt : C(Set.Icc (0 : ℝ) 1, ClosedD2) := swarmPathConcat β₁ v_23 hj_v12
  have hu_alt_ne : ∀ t, u_alt t ≠ u_exc := fun t => by
    dsimp only [u_alt, u_23, swarmPathConcat, ContinuousMap.coe_mk]
    split_ifs
    · exact hcap_ne_exc _ _
    · exact hwest_ne_exc _
    · exact hcap_ne_exc _ _
  have hu_alt_0 : u_f swarmUnitI0 = u_alt swarmUnitI0 := by
    rw [swarmPathConcat_zero]; change u_f swarmUnitI0 = symCapBPoint (α₁ swarmUnitI0) true
    rw [closedD2SegPath_zero, hu_f_0]
  have hu_alt_1 : u_f swarmUnitI1 = u_alt swarmUnitI1 := by
    rw [swarmPathConcat_one, swarmPathConcat_one]
    change u_f swarmUnitI1 = symCapBPoint (α₃ swarmUnitI1) false
    rw [closedD2SegPath_one, hu_f_1]
  have hv_alt_0 : (ContinuousMap.const _ off) swarmUnitI0 = v_alt swarmUnitI0 := by
    rw [swarmPathConcat_zero, ContinuousMap.const_apply, closedD2SegPath_zero]
  have hv_alt_1 : (ContinuousMap.const _ off) swarmUnitI1 = v_alt swarmUnitI1 := by
    rw [swarmPathConcat_one, swarmPathConcat_one, ContinuousMap.const_apply, closedD2SegPath_one]
  let H₁ : SwarmW09BSegHomotopy M
      (S.sphere.framing.comp (u_f.prodMk (ContinuousMap.const _ off)))
      (S.sphere.framing.comp (u_alt.prodMk v_alt)) :=
    (SwarmW09BSegHomotopy.ofPuncturedSphereProd u_exc u_f u_alt (ContinuousMap.const _ off) v_alt
      hu_f_ne hu_alt_ne hu_alt_0 hu_alt_1 hv_alt_0 hv_alt_1).map S.sphere.framing
  -- Step 2: Invoke public `swarmW13_sym_ribbonB_homotopy` on `swarmV5SealWestArcB` at `a_star = a0`
  let f_mid : C(ClosedD2, M) :=
    ⟨fun q => S.sphere.core (swarmV5SealWestArcB (swarmClampIcc (q.1 0))),
      S.sphere.core.continuous.comp (swarmV5SealWestArcB.continuous.comp
        (continuous_swarmClampIcc.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)))⟩
  let g_mid : C(ClosedD2, M) :=
    ⟨fun q => M_B.framing (a0, closedD2SegPath w0p w0m (swarmClampIcc (q.1 0))),
      M_B.framing.continuous.comp (continuous_const.prodMk
        ((closedD2SegPath w0p w0m).continuous.comp
          (continuous_swarmClampIcc.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val))))⟩
  have hf_mid_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      S.sphere.core (swarmV5SealWestArcB t) = f_mid (closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2) := fun t => by
    change S.sphere.core (swarmV5SealWestArcB t) =
      S.sphere.core (swarmV5SealWestArcB (swarmClampIcc ((closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2).1 0)))
    rw [swarmV5Seal_closedD2Seg_zero_e0_coord0, Subtype.ext (swarmClampIcc_eq_of_mem t.2.1 t.2.2)]
  have hg_mid_eq : (M_B.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) =
      g_mid.comp (closedD2SegPath swarmV5SealD2Zero swarmV5SealD2E0) := by
    ext t
    change M_B.framing (a0, closedD2SegPath w0p w0m t) =
      M_B.framing (a0, closedD2SegPath w0p w0m (swarmClampIcc ((closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2).1 0)))
    rw [swarmV5Seal_closedD2Seg_zero_e0_coord0, Subtype.ext (swarmClampIcc_eq_of_mem t.2.1 t.2.2)]
  let H_fib0 : SwarmW09BSegHomotopy M
      (M_B.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m)))
      (g_mid.comp (closedD2SegPath swarmV5SealD2Zero swarmV5SealD2E0)) :=
    swarmV5SealSegHomotopyCast (SwarmW09BSegHomotopy.refl _) rfl hg_mid_eq
  let BigU : Set M :=
    Set.range S.sphere.framing ∪ Set.range M_B.framing ∪
      (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32}) ∪
      Set.range H_fib.toContinuousMap
  have hS_core_sub : (S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) ⊆ Set.range S.sphere.framing := by
    rintro _ ⟨u, _, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hHfib0_sub : Set.range H_fib0.toContinuousMap ⊆ Set.range M_B.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hSub_mid : (S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) ∪ Set.range M_B.framing ∪
      (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 0 ≤ -1 / 2 ∧ z 2 ≤ -3 / 32}) ∪
      Set.range H_fib0.toContinuousMap ⊆ BigU := by
    intro x hx
    rcases hx with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (hS_core_sub h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr (hHfib0_sub h)))
  obtain ⟨W_mid_in⟩ := swarmW13_sym_ribbonB_homotopy hR hε0 hε1 hηM hεM hMB_col S (Obs := BigUᶜ)
    (f := f_mid) (g := g_mid) (x₁ := swarmV5SealD2Zero) (x₂ := swarmV5SealD2E0)
    (y₁ := swarmV5SealD2Zero) (y₂ := swarmV5SealD2E0) (a_star := a0)
    swarmV5SealWestArcB hwest_ne_hit hf_mid_eq hwest_0 hwest_1 H_fib0
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inl (Or.inl (hS_core_sub hx)))))
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inl (Or.inr hx))))
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inr hx)))
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inl (Or.inr (hHfib0_sub hx)))))
    (hSmall_all.mono hSub_mid)
  obtain ⟨H_mid_map, hmid_top', hmid_bot', hmid_left', hmid_right', hmid_in_big, _⟩ := W_mid_in.toSegHomotopy
  have hmid_sub_BigU : Set.range H_mid_map ⊆ BigU := by
    intro x hx; by_contra hnot; exact Set.disjoint_left.mp hmid_in_big hx hnot
  let H_mid : SwarmW09BSegHomotopy M
      (S.sphere.framing.comp (swarmV5SealWestArcB.prodMk (ContinuousMap.const _ a0)))
      (M_B.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) := {
    toContinuousMap := H_mid_map
    top_eq := fun t => (hmid_top' t).trans (hf_mid_eq t).symm
    bot_eq := fun t => (hmid_bot' t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hg_mid_eq.symm)
    left_eq := fun s => (hmid_left' s).trans (by
      change S.sphere.core (swarmV5SealWestArcB (swarmClampIcc ((0 : Euc 2) 0))) =
        S.sphere.core (swarmV5SealWestArcB swarmUnitI0)
      congr 2; exact Subtype.ext (swarmClampIcc_eq_of_mem le_rfl zero_le_one))
    right_eq := fun s => (hmid_right' s).trans (by
      change S.sphere.core (swarmV5SealWestArcB (swarmClampIcc (swarmV5SealD2E0.1 0))) =
        S.sphere.core (swarmV5SealWestArcB swarmUnitI1)
      have he0 : swarmV5SealD2E0.1 0 = 1 := rfl
      rw [he0]; congr 2; exact Subtype.ext (swarmClampIcc_eq_of_mem zero_le_one le_rfl)) }
  -- Horizontally concatenate `refl leg1 ++ (H_mid ++ refl leg3)`
  let leg1_M : C(Set.Icc (0 : ℝ) 1, M) := S.sphere.framing.comp (u_leg1.prodMk β₁)
  let leg3_M : C(Set.Icc (0 : ℝ) 1, M) := S.sphere.framing.comp (u_leg3.prodMk β₃)
  have hjoin23 : (S.sphere.framing.comp (swarmV5SealWestArcB.prodMk (ContinuousMap.const _ a0))) swarmUnitI1 =
      leg3_M swarmUnitI0 :=
    congrArg S.sphere.framing (Prod.ext hj_u23 hj_v23)
  let H_23 := SwarmW09BSegHomotopy.hConcat H_mid (SwarmW09BSegHomotopy.refl leg3_M) hjoin23
  have hjoin12 : leg1_M swarmUnitI1 =
      (swarmPathConcat (S.sphere.framing.comp (swarmV5SealWestArcB.prodMk (ContinuousMap.const _ a0))) leg3_M hjoin23)
        swarmUnitI0 := by
    rw [swarmPathConcat_zero]
    have hu : u_leg1 swarmUnitI1 = swarmV5SealWestArcB swarmUnitI0 := by
      simpa only [u_23, swarmPathConcat_zero] using hj_u12
    have hv : β₁ swarmUnitI1 = a0 := by
      simpa only [v_23, swarmPathConcat_zero, ContinuousMap.const_apply] using hj_v12
    exact congrArg S.sphere.framing (Prod.ext hu hv)
  have hcat_123_eq : (S.sphere.framing.comp (u_alt.prodMk v_alt)) =
      swarmPathConcat leg1_M
        (swarmPathConcat (S.sphere.framing.comp (swarmV5SealWestArcB.prodMk (ContinuousMap.const _ a0))) leg3_M hjoin23)
        hjoin12 := by
    ext t
    change S.sphere.framing (if t.1 ≤ 1 / 2 then u_leg1 (swarmClampIcc (2 * t.1))
        else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
          swarmV5SealWestArcB (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1))
        else u_leg3 (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1)),
      if t.1 ≤ 1 / 2 then β₁ (swarmClampIcc (2 * t.1))
        else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then a0
        else β₃ (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1))) =
      (if t.1 ≤ 1 / 2 then leg1_M (swarmClampIcc (2 * t.1))
        else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
          S.sphere.framing (swarmV5SealWestArcB (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1)), a0)
        else leg3_M (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1)))
    split_ifs <;> rfl
  let H₂_raw := SwarmW09BSegHomotopy.hConcat (SwarmW09BSegHomotopy.refl leg1_M) H_23 hjoin12
  -- Step 3: Lift bottom of `H₂_raw` to a 3-piece path in `StandardHandle`, collapse via `ofStandardHandle`
  let w_leg1 : C(Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun t => swarmV5SealSymPushSheetB S hε0 hηM (β₁ t) true, by
      refine Continuous.subtype_mk ?_ _
      have hc0 : Continuous (fun t => (S.η / η_M) * (β₁ t).1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp β₁.continuous))
      have hc1 : Continuous (fun t => (1 : ℝ) * ((ε + S.η * (β₁ t).1 1) / η_M)) :=
        continuous_const.mul ((continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp β₁.continuous)))).div_const η_M)
      have heq : (fun t => (swarmV5SealSymPushSheetB S hε0 hηM (β₁ t) true).1) =
          fun t => WithLp.toLp 2 (fun i : Fin 2 => ![fun t => (S.η / η_M) * (β₁ t).1 0,
            fun t => (1 : ℝ) * ((ε + S.η * (β₁ t).1 1) / η_M)] i t) := by
        funext t; ext i; fin_cases i <;> rfl
      change Continuous (fun t => (swarmV5SealSymPushSheetB S hε0 hηM (β₁ t) true).1)
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact hc0; exact hc1)⟩
  let w_leg3 : C(Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun t => swarmV5SealSymPushSheetB S hε0 hηM (β₃ t) false, by
      refine Continuous.subtype_mk ?_ _
      have hc0 : Continuous (fun t => (S.η / η_M) * (β₃ t).1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp β₃.continuous))
      have hc1 : Continuous (fun t => (-1 : ℝ) * ((ε + S.η * (β₃ t).1 1) / η_M)) :=
        continuous_const.mul ((continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp β₃.continuous)))).div_const η_M)
      have heq : (fun t => (swarmV5SealSymPushSheetB S hε0 hηM (β₃ t) false).1) =
          fun t => WithLp.toLp 2 (fun i : Fin 2 => ![fun t => (S.η / η_M) * (β₃ t).1 0,
            fun t => (-1 : ℝ) * ((ε + S.η * (β₃ t).1 1) / η_M)] i t) := by
        funext t; ext i; fin_cases i <;> rfl
      change Continuous (fun t => (swarmV5SealSymPushSheetB S hε0 hηM (β₃ t) false).1)
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact hc0; exact hc1)⟩
  have hw0p_eq : swarmV5SealSymPushSheetB S hε0 hηM a0 true = w0p := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [swarmV5SealSymPushSheetB, w0p, symSheetOffset, a0, swarmV5SealD2Zero]
  have hw0m_eq : swarmV5SealSymPushSheetB S hε0 hηM a0 false = w0m := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [swarmV5SealSymPushSheetB, w0m, symSheetOffset, a0, swarmV5SealD2Zero]
  have hsh_23_j : ((ContinuousMap.const (Set.Icc (0 : ℝ) 1) a0).prodMk (closedD2SegPath w0p w0m)) swarmUnitI1 =
      (α₃.prodMk w_leg3) swarmUnitI0 := by
    apply Prod.ext
    · change a0 = α₃ swarmUnitI0; rw [closedD2SegPath_zero]
    · change closedD2SegPath w0p w0m swarmUnitI1 = swarmV5SealSymPushSheetB S hε0 hηM (β₃ swarmUnitI0) false
      rw [closedD2SegPath_one, closedD2SegPath_zero, hw0m_eq]
  let sh_23 : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m)) (α₃.prodMk w_leg3) hsh_23_j
  have hsh_123_j : (α₁.prodMk w_leg1) swarmUnitI1 = sh_23 swarmUnitI0 := by
    rw [swarmPathConcat_zero]; apply Prod.ext
    · change α₁ swarmUnitI1 = a0; rw [closedD2SegPath_one]
    · change swarmV5SealSymPushSheetB S hε0 hηM (β₁ swarmUnitI1) true = closedD2SegPath w0p w0m swarmUnitI0
      rw [closedD2SegPath_one, closedD2SegPath_zero, hw0p_eq]
  let sh_123 : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat (α₁.prodMk w_leg1) sh_23 hsh_123_j
  have hbot23_j : (M_B.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) swarmUnitI1 =
      leg3_M swarmUnitI0 := by
    rw [H_mid.end_eq_one, hjoin23]
  have hbot12_j : leg1_M swarmUnitI1 =
      (swarmPathConcat (M_B.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) leg3_M hbot23_j)
        swarmUnitI0 := by
    rw [swarmPathConcat_zero, H_mid.end_eq_zero]
    simpa only [swarmPathConcat_zero] using hjoin12
  have hbot2_eq : swarmPathConcat leg1_M
      (swarmPathConcat (M_B.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) leg3_M hbot23_j)
      hbot12_j =
      M_B.framing.comp sh_123 := by
    ext t
    change (if t.1 ≤ 1 / 2 then leg1_M (swarmClampIcc (2 * t.1))
      else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
        M_B.framing (a0, closedD2SegPath w0p w0m (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1)))
      else leg3_M (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1))) =
      M_B.framing (if t.1 ≤ 1 / 2 then (α₁ (swarmClampIcc (2 * t.1)), w_leg1 (swarmClampIcc (2 * t.1)))
      else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
        (a0, closedD2SegPath w0p w0m (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1)))
      else (α₃ (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1)),
            w_leg3 (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1))))
    split_ifs
    · exact swarmV5Seal_symCapB_framing_eq S hε0 hηM _ _ true
    · rfl
    · exact swarmV5Seal_symCapB_framing_eq S hε0 hηM _ _ false
  let H₂ := swarmV5SealSegHomotopyCast H₂_raw hcat_123_eq.symm hbot2_eq
  let H₃ : SwarmW09BSegHomotopy M (M_B.framing.comp sh_123)
      (M_B.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w1p w1m))) :=
    (SwarmW09BSegHomotopy.ofStandardHandle sh_123 ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w1p w1m))
      (by rw [swarmPathConcat_zero]; apply Prod.ext
          · change α₁ swarmUnitI0 = closedD2SegPath u₁p u₁m swarmUnitI0; rw [closedD2SegPath_zero, closedD2SegPath_zero]
          · change swarmV5SealSymPushSheetB S hε0 hηM (β₁ swarmUnitI0) true = closedD2SegPath w1p w1m swarmUnitI0
            rw [closedD2SegPath_zero, closedD2SegPath_zero])
      (by rw [swarmPathConcat_one, swarmPathConcat_one]; apply Prod.ext
          · change α₃ swarmUnitI1 = closedD2SegPath u₁p u₁m swarmUnitI1; rw [closedD2SegPath_one, closedD2SegPath_one]
          · change swarmV5SealSymPushSheetB S hε0 hηM (β₃ swarmUnitI1) false = closedD2SegPath w1p w1m swarmUnitI1
            rw [closedD2SegPath_one, closedD2SegPath_one])).map M_B.framing
  let H := ((H₁.trans H₂).trans H₃).trans H_fib
  have hR1 : Set.range H₁.toContinuousMap ⊆ Set.range S.sphere.framing := by
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  have hR2 : Set.range H₂.toContinuousMap ⊆ BigU := by
    change Set.range H₂_raw.toContinuousMap ⊆ BigU
    refine (SwarmW09BSegHomotopy.hConcat_range _ _ _).trans (Set.union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩; exact Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
    · refine (SwarmW09BSegHomotopy.hConcat_range _ _ _).trans (Set.union_subset hmid_sub_BigU ?_)
      rintro _ ⟨p, rfl⟩; exact Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
  have hR3 : Set.range H₃.toContinuousMap ⊆ Set.range M_B.framing := by
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  have hR_all : Set.range H.toContinuousMap ⊆ BigU := by
    refine (SwarmW09BSegHomotopy.trans_range _ _).trans (Set.union_subset ?_ (fun x hx => Or.inr hx))
    refine (SwarmW09BSegHomotopy.trans_range _ _).trans (Set.union_subset ?_ (fun x hx => Or.inl (Or.inl (Or.inr (hR3 hx)))))
    exact (SwarmW09BSegHomotopy.trans_range _ _).trans
      (Set.union_subset (fun x hx => Or.inl (Or.inl (Or.inl (hR1 hx)))) hR2)
  have hAvoid_BigU : Disjoint BigU Obs :=
    ((hAvoid_S.union_left hAvoid_MB).union_left hAvoid_rib).union_left hAvoid_fib
  exact ⟨H, hAvoid_BigU.mono_left hR_all, hSmall_all.mono hR_all⟩

/-- **Generalized Pushoff Ribbon Homotopy on `±M_A` (`swarmV5Seal_sym_pushoff_ribbonA_homotopy`)**:
Exact symmetric counterpart of `swarmV5Seal_sym_pushoff_ribbonB_homotopy` on the `±M_A` sheets! -/
theorem swarmV5Seal_sym_pushoff_ribbonA_homotopy
    {r : M → HalfLine} {η : ControlRadius} {Obs K : Set M}
    {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (off : ClosedD2) {u_exc : SphereS2} (hu_exc : 1 / 2 < u_exc.1 0)
    {u₁p u₁m : ClosedD2}
    (u_f : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hu_f_ne : ∀ t, u_f t ≠ u_exc)
    (hu_f_0 : u_f swarmUnitI0 = symCapAPoint u₁p true)
    (hu_f_1 : u_f swarmUnitI1 = symCapAPoint u₁m false)
    {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      (M_A.framing.comp ((closedD2SegPath u₁p u₁m).prodMk
        (closedD2SegPath (swarmV5SealSymPushSheetA S hε0 hηM off true)
          (swarmV5SealSymPushSheetA S hε0 hηM off false))))
      γ₂)
    (hAvoid_S : Disjoint (Set.range S.sphere.framing) Obs)
    (hAvoid_MA : Disjoint (Set.range M_A.framing) Obs)
    (hAvoid_rib : Disjoint (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32}) Obs)
    (hAvoid_fib : Disjoint (Set.range H_fib.toContinuousMap) Obs)
    (hSmall_all : HasControlDiameter r η
      (Set.range S.sphere.framing ∪ Set.range M_A.framing ∪
        (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32}) ∪
        Set.range H_fib.toContinuousMap)) :
    ∃ H : SwarmW09BSegHomotopy M
        (S.sphere.framing.comp (u_f.prodMk (ContinuousMap.const _ off))) γ₂,
      Disjoint (Set.range H.toContinuousMap) Obs ∧
      HasControlDiameter r η (Set.range H.toContinuousMap) := by
  let a0 := swarmV5SealD2Zero
  let w0p := symSheetOffset hε0 hηM hεM true
  let w0m := symSheetOffset hε0 hηM hεM false
  let w1p := swarmV5SealSymPushSheetA S hε0 hηM off true
  let w1m := swarmV5SealSymPushSheetA S hε0 hηM off false
  let α₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath u₁p a0
  let β₁ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath off a0
  let u_leg1 : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapAPoint (α₁ t) true, (continuous_symCapAPoint true).comp α₁.continuous⟩
  let α₃ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath a0 u₁m
  let β₃ : C(Set.Icc (0 : ℝ) 1, ClosedD2) := closedD2SegPath a0 off
  let u_leg3 : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    ⟨fun t => symCapAPoint (α₃ t) false, (continuous_symCapAPoint false).comp α₃.continuous⟩
  have hcap_ne_exc : ∀ (u : ClosedD2) (b : Bool), symCapAPoint u b ≠ u_exc := fun u b h => by
    have h0 : u.1 0 / 8 = u_exc.1 0 := by simpa [symCapAPoint] using congrArg (fun q : SphereS2 => q.1 0) h
    have hu : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
    linarith [(abs_le.mp hu).2]
  have hwest_0 : swarmV5SealWestArcA swarmUnitI0 = symCapAPoint a0 true := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [swarmV5SealWestArcA, swarmUnitI0, symCapAPoint, a0, swarmV5SealD2Zero]
  have hwest_1 : swarmV5SealWestArcA swarmUnitI1 = symCapAPoint a0 false := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [swarmV5SealWestArcA, swarmUnitI1, symCapAPoint, a0, swarmV5SealD2Zero]
  have hwest_ne_hit : ∀ t : Set.Icc (0 : ℝ) 1, swarmV5SealWestArcA t ≠ symHitPole := fun t h => by
    have h0 : -Real.sin (Real.pi * t.1) = 1 := by
      simpa [swarmV5SealWestArcA, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) h
    have hs : 0 ≤ Real.sin (Real.pi * t.1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [Real.pi_pos, t.2.2])
    linarith
  have hwest_ne_exc : ∀ t : Set.Icc (0 : ℝ) 1, swarmV5SealWestArcA t ≠ u_exc := fun t h => by
    have h0 : -Real.sin (Real.pi * t.1) = u_exc.1 0 := by
      simpa [swarmV5SealWestArcA] using congrArg (fun q : SphereS2 => q.1 0) h
    have hs : 0 ≤ Real.sin (Real.pi * t.1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [Real.pi_pos, t.2.2])
    linarith
  have hj_u23 : swarmV5SealWestArcA swarmUnitI1 = u_leg3 swarmUnitI0 := by
    change _ = symCapAPoint (α₃ swarmUnitI0) false; rw [closedD2SegPath_zero, hwest_1]
  have hj_v23 : (ContinuousMap.const (Set.Icc (0 : ℝ) 1) a0) swarmUnitI1 = β₃ swarmUnitI0 := by
    rw [ContinuousMap.const_apply, closedD2SegPath_zero]
  let u_23 : C(Set.Icc (0 : ℝ) 1, SphereS2) := swarmPathConcat swarmV5SealWestArcA u_leg3 hj_u23
  let v_23 : C(Set.Icc (0 : ℝ) 1, ClosedD2) := swarmPathConcat (ContinuousMap.const _ a0) β₃ hj_v23
  have hj_u12 : u_leg1 swarmUnitI1 = u_23 swarmUnitI0 := by
    rw [swarmPathConcat_zero]; change symCapAPoint (α₁ swarmUnitI1) true = _
    rw [closedD2SegPath_one, hwest_0]
  have hj_v12 : β₁ swarmUnitI1 = v_23 swarmUnitI0 := by
    rw [swarmPathConcat_zero, closedD2SegPath_one]; rfl
  let u_alt : C(Set.Icc (0 : ℝ) 1, SphereS2) := swarmPathConcat u_leg1 u_23 hj_u12
  let v_alt : C(Set.Icc (0 : ℝ) 1, ClosedD2) := swarmPathConcat β₁ v_23 hj_v12
  have hu_alt_ne : ∀ t, u_alt t ≠ u_exc := fun t => by
    dsimp only [u_alt, u_23, swarmPathConcat, ContinuousMap.coe_mk]
    split_ifs
    · exact hcap_ne_exc _ _
    · exact hwest_ne_exc _
    · exact hcap_ne_exc _ _
  have hu_alt_0 : u_f swarmUnitI0 = u_alt swarmUnitI0 := by
    rw [swarmPathConcat_zero]; change u_f swarmUnitI0 = symCapAPoint (α₁ swarmUnitI0) true
    rw [closedD2SegPath_zero, hu_f_0]
  have hu_alt_1 : u_f swarmUnitI1 = u_alt swarmUnitI1 := by
    rw [swarmPathConcat_one, swarmPathConcat_one]
    change u_f swarmUnitI1 = symCapAPoint (α₃ swarmUnitI1) false
    rw [closedD2SegPath_one, hu_f_1]
  have hv_alt_0 : (ContinuousMap.const _ off) swarmUnitI0 = v_alt swarmUnitI0 := by
    rw [swarmPathConcat_zero, ContinuousMap.const_apply, closedD2SegPath_zero]
  have hv_alt_1 : (ContinuousMap.const _ off) swarmUnitI1 = v_alt swarmUnitI1 := by
    rw [swarmPathConcat_one, swarmPathConcat_one, ContinuousMap.const_apply, closedD2SegPath_one]
  let H₁ : SwarmW09BSegHomotopy M
      (S.sphere.framing.comp (u_f.prodMk (ContinuousMap.const _ off)))
      (S.sphere.framing.comp (u_alt.prodMk v_alt)) :=
    (SwarmW09BSegHomotopy.ofPuncturedSphereProd u_exc u_f u_alt (ContinuousMap.const _ off) v_alt
      hu_f_ne hu_alt_ne hu_alt_0 hu_alt_1 hv_alt_0 hv_alt_1).map S.sphere.framing
  let f_mid : C(ClosedD2, M) :=
    ⟨fun q => S.sphere.core (swarmV5SealWestArcA (swarmClampIcc (q.1 0))),
      S.sphere.core.continuous.comp (swarmV5SealWestArcA.continuous.comp
        (continuous_swarmClampIcc.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)))⟩
  let g_mid : C(ClosedD2, M) :=
    ⟨fun q => M_A.framing (a0, closedD2SegPath w0p w0m (swarmClampIcc (q.1 0))),
      M_A.framing.continuous.comp (continuous_const.prodMk
        ((closedD2SegPath w0p w0m).continuous.comp
          (continuous_swarmClampIcc.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val))))⟩
  have hf_mid_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      S.sphere.core (swarmV5SealWestArcA t) = f_mid (closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2) := fun t => by
    change S.sphere.core (swarmV5SealWestArcA t) =
      S.sphere.core (swarmV5SealWestArcA (swarmClampIcc ((closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2).1 0)))
    rw [swarmV5Seal_closedD2Seg_zero_e0_coord0, Subtype.ext (swarmClampIcc_eq_of_mem t.2.1 t.2.2)]
  have hg_mid_eq : (M_A.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) =
      g_mid.comp (closedD2SegPath swarmV5SealD2Zero swarmV5SealD2E0) := by
    ext t
    change M_A.framing (a0, closedD2SegPath w0p w0m t) =
      M_A.framing (a0, closedD2SegPath w0p w0m (swarmClampIcc ((closedD2Seg swarmV5SealD2Zero swarmV5SealD2E0 t.1 t.2.1 t.2.2).1 0)))
    rw [swarmV5Seal_closedD2Seg_zero_e0_coord0, Subtype.ext (swarmClampIcc_eq_of_mem t.2.1 t.2.2)]
  let H_fib0 : SwarmW09BSegHomotopy M
      (M_A.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m)))
      (g_mid.comp (closedD2SegPath swarmV5SealD2Zero swarmV5SealD2E0)) :=
    swarmV5SealSegHomotopyCast (SwarmW09BSegHomotopy.refl _) rfl hg_mid_eq
  let BigU : Set M :=
    Set.range S.sphere.framing ∪ Set.range M_A.framing ∪
      (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32}) ∪
      Set.range H_fib.toContinuousMap
  have hS_core_sub : (S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) ⊆ Set.range S.sphere.framing := by
    rintro _ ⟨u, _, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hHfib0_sub : Set.range H_fib0.toContinuousMap ⊆ Set.range M_A.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hSub_mid : (S.sphere.core '' {u : SphereS2 | u ≠ symHitPole}) ∪ Set.range M_A.framing ∪
      (C.scaledEmbed '' {z : Euc4 | z ∈ Metric.ball (0 : Euc4) 2 ∧ z 2 ≤ -1 / 2 ∧ z 0 ≤ -3 / 32}) ∪
      Set.range H_fib0.toContinuousMap ⊆ BigU := by
    intro x hx
    rcases hx with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (hS_core_sub h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr (hHfib0_sub h)))
  obtain ⟨W_mid_in⟩ := swarmW13_sym_ribbonA_homotopy hR hε0 hε1 hηM hεM hMA_col S (Obs := BigUᶜ)
    (f := f_mid) (g := g_mid) (x₁ := swarmV5SealD2Zero) (x₂ := swarmV5SealD2E0)
    (y₁ := swarmV5SealD2Zero) (y₂ := swarmV5SealD2E0) (a_star := a0)
    swarmV5SealWestArcA hwest_ne_hit hf_mid_eq hwest_0 hwest_1 H_fib0
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inl (Or.inl (hS_core_sub hx)))))
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inl (Or.inr hx))))
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inr hx)))
    (Set.disjoint_left.mpr fun x hx hnot => hnot (Or.inl (Or.inl (Or.inr (hHfib0_sub hx)))))
    (hSmall_all.mono hSub_mid)
  obtain ⟨H_mid_map, hmid_top', hmid_bot', hmid_left', hmid_right', hmid_in_big, _⟩ := W_mid_in.toSegHomotopy
  have hmid_sub_BigU : Set.range H_mid_map ⊆ BigU := by
    intro x hx; by_contra hnot; exact Set.disjoint_left.mp hmid_in_big hx hnot
  let H_mid : SwarmW09BSegHomotopy M
      (S.sphere.framing.comp (swarmV5SealWestArcA.prodMk (ContinuousMap.const _ a0)))
      (M_A.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) := {
    toContinuousMap := H_mid_map
    top_eq := fun t => (hmid_top' t).trans (hf_mid_eq t).symm
    bot_eq := fun t => (hmid_bot' t).trans (congrArg (fun p : C(Set.Icc (0 : ℝ) 1, M) => p t) hg_mid_eq.symm)
    left_eq := fun s => (hmid_left' s).trans (by
      change S.sphere.core (swarmV5SealWestArcA (swarmClampIcc ((0 : Euc 2) 0))) =
        S.sphere.core (swarmV5SealWestArcA swarmUnitI0)
      congr 2; exact Subtype.ext (swarmClampIcc_eq_of_mem le_rfl zero_le_one))
    right_eq := fun s => (hmid_right' s).trans (by
      change S.sphere.core (swarmV5SealWestArcA (swarmClampIcc (swarmV5SealD2E0.1 0))) =
        S.sphere.core (swarmV5SealWestArcA swarmUnitI1)
      have he0 : swarmV5SealD2E0.1 0 = 1 := rfl
      rw [he0]; congr 2; exact Subtype.ext (swarmClampIcc_eq_of_mem zero_le_one le_rfl)) }
  let leg1_M : C(Set.Icc (0 : ℝ) 1, M) := S.sphere.framing.comp (u_leg1.prodMk β₁)
  let leg3_M : C(Set.Icc (0 : ℝ) 1, M) := S.sphere.framing.comp (u_leg3.prodMk β₃)
  have hjoin23 : (S.sphere.framing.comp (swarmV5SealWestArcA.prodMk (ContinuousMap.const _ a0))) swarmUnitI1 =
      leg3_M swarmUnitI0 :=
    congrArg S.sphere.framing (Prod.ext hj_u23 hj_v23)
  let H_23 := SwarmW09BSegHomotopy.hConcat H_mid (SwarmW09BSegHomotopy.refl leg3_M) hjoin23
  have hjoin12 : leg1_M swarmUnitI1 =
      (swarmPathConcat (S.sphere.framing.comp (swarmV5SealWestArcA.prodMk (ContinuousMap.const _ a0))) leg3_M hjoin23)
        swarmUnitI0 := by
    rw [swarmPathConcat_zero]
    have hu : u_leg1 swarmUnitI1 = swarmV5SealWestArcA swarmUnitI0 := by
      simpa only [u_23, swarmPathConcat_zero] using hj_u12
    have hv : β₁ swarmUnitI1 = a0 := by
      simpa only [v_23, swarmPathConcat_zero, ContinuousMap.const_apply] using hj_v12
    exact congrArg S.sphere.framing (Prod.ext hu hv)
  have hcat_123_eq : (S.sphere.framing.comp (u_alt.prodMk v_alt)) =
      swarmPathConcat leg1_M
        (swarmPathConcat (S.sphere.framing.comp (swarmV5SealWestArcA.prodMk (ContinuousMap.const _ a0))) leg3_M hjoin23)
        hjoin12 := by
    ext t
    change S.sphere.framing (if t.1 ≤ 1 / 2 then u_leg1 (swarmClampIcc (2 * t.1))
        else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
          swarmV5SealWestArcA (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1))
        else u_leg3 (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1)),
      if t.1 ≤ 1 / 2 then β₁ (swarmClampIcc (2 * t.1))
        else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then a0
        else β₃ (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1))) =
      (if t.1 ≤ 1 / 2 then leg1_M (swarmClampIcc (2 * t.1))
        else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
          S.sphere.framing (swarmV5SealWestArcA (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1)), a0)
        else leg3_M (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1)))
    split_ifs <;> rfl
  let H₂_raw := SwarmW09BSegHomotopy.hConcat (SwarmW09BSegHomotopy.refl leg1_M) H_23 hjoin12
  let w_leg1 : C(Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun t => swarmV5SealSymPushSheetA S hε0 hηM (β₁ t) true, by
      refine Continuous.subtype_mk ?_ _
      have hc0 : Continuous (fun t => -(S.η / η_M) * (β₁ t).1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp β₁.continuous))
      have hc1 : Continuous (fun t => (1 : ℝ) * ((ε + S.η * (β₁ t).1 1) / η_M)) :=
        continuous_const.mul ((continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp β₁.continuous)))).div_const η_M)
      have heq : (fun t => (swarmV5SealSymPushSheetA S hε0 hηM (β₁ t) true).1) =
          fun t => WithLp.toLp 2 (fun i : Fin 2 => ![fun t => -(S.η / η_M) * (β₁ t).1 0,
            fun t => (1 : ℝ) * ((ε + S.η * (β₁ t).1 1) / η_M)] i t) := by
        funext t; ext i; fin_cases i <;> rfl
      change Continuous (fun t => (swarmV5SealSymPushSheetA S hε0 hηM (β₁ t) true).1)
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact hc0; exact hc1)⟩
  let w_leg3 : C(Set.Icc (0 : ℝ) 1, ClosedD2) :=
    ⟨fun t => swarmV5SealSymPushSheetA S hε0 hηM (β₃ t) false, by
      refine Continuous.subtype_mk ?_ _
      have hc0 : Continuous (fun t => -(S.η / η_M) * (β₃ t).1 0) :=
        continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp β₃.continuous))
      have hc1 : Continuous (fun t => (-1 : ℝ) * ((ε + S.η * (β₃ t).1 1) / η_M)) :=
        continuous_const.mul ((continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp β₃.continuous)))).div_const η_M)
      have heq : (fun t => (swarmV5SealSymPushSheetA S hε0 hηM (β₃ t) false).1) =
          fun t => WithLp.toLp 2 (fun i : Fin 2 => ![fun t => -(S.η / η_M) * (β₃ t).1 0,
            fun t => (-1 : ℝ) * ((ε + S.η * (β₃ t).1 1) / η_M)] i t) := by
        funext t; ext i; fin_cases i <;> rfl
      change Continuous (fun t => (swarmV5SealSymPushSheetA S hε0 hηM (β₃ t) false).1)
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact hc0; exact hc1)⟩
  have hw0p_eq : swarmV5SealSymPushSheetA S hε0 hηM a0 true = w0p := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [swarmV5SealSymPushSheetA, w0p, symSheetOffset, a0, swarmV5SealD2Zero]
  have hw0m_eq : swarmV5SealSymPushSheetA S hε0 hηM a0 false = w0m := by
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [swarmV5SealSymPushSheetA, w0m, symSheetOffset, a0, swarmV5SealD2Zero]
  have hsh_23_j : ((ContinuousMap.const (Set.Icc (0 : ℝ) 1) a0).prodMk (closedD2SegPath w0p w0m)) swarmUnitI1 =
      (α₃.prodMk w_leg3) swarmUnitI0 := by
    apply Prod.ext
    · change a0 = α₃ swarmUnitI0; rw [closedD2SegPath_zero]
    · change closedD2SegPath w0p w0m swarmUnitI1 = swarmV5SealSymPushSheetA S hε0 hηM (β₃ swarmUnitI0) false
      rw [closedD2SegPath_one, closedD2SegPath_zero, hw0m_eq]
  let sh_23 : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m)) (α₃.prodMk w_leg3) hsh_23_j
  have hsh_123_j : (α₁.prodMk w_leg1) swarmUnitI1 = sh_23 swarmUnitI0 := by
    rw [swarmPathConcat_zero]; apply Prod.ext
    · change α₁ swarmUnitI1 = a0; rw [closedD2SegPath_one]
    · change swarmV5SealSymPushSheetA S hε0 hηM (β₁ swarmUnitI1) true = closedD2SegPath w0p w0m swarmUnitI0
      rw [closedD2SegPath_one, closedD2SegPath_zero, hw0p_eq]
  let sh_123 : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat (α₁.prodMk w_leg1) sh_23 hsh_123_j
  have hbot23_j : (M_A.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) swarmUnitI1 =
      leg3_M swarmUnitI0 := by
    rw [H_mid.end_eq_one, hjoin23]
  have hbot12_j : leg1_M swarmUnitI1 =
      (swarmPathConcat (M_A.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) leg3_M hbot23_j)
        swarmUnitI0 := by
    rw [swarmPathConcat_zero, H_mid.end_eq_zero]
    simpa only [swarmPathConcat_zero] using hjoin12
  have hbot2_eq : swarmPathConcat leg1_M
      (swarmPathConcat (M_A.framing.comp ((ContinuousMap.const _ a0).prodMk (closedD2SegPath w0p w0m))) leg3_M hbot23_j)
      hbot12_j =
      M_A.framing.comp sh_123 := by
    ext t
    change (if t.1 ≤ 1 / 2 then leg1_M (swarmClampIcc (2 * t.1))
      else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
        M_A.framing (a0, closedD2SegPath w0p w0m (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1)))
      else leg3_M (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1))) =
      M_A.framing (if t.1 ≤ 1 / 2 then (α₁ (swarmClampIcc (2 * t.1)), w_leg1 (swarmClampIcc (2 * t.1)))
      else if (swarmClampIcc (2 * t.1 - 1)).1 ≤ 1 / 2 then
        (a0, closedD2SegPath w0p w0m (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1)))
      else (α₃ (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1)),
            w_leg3 (swarmClampIcc (2 * (swarmClampIcc (2 * t.1 - 1)).1 - 1))))
    split_ifs
    · exact swarmV5Seal_symCapA_framing_eq S hε0 hηM _ _ true
    · rfl
    · exact swarmV5Seal_symCapA_framing_eq S hε0 hηM _ _ false
  let H₂ := swarmV5SealSegHomotopyCast H₂_raw hcat_123_eq.symm hbot2_eq
  let H₃ : SwarmW09BSegHomotopy M (M_A.framing.comp sh_123)
      (M_A.framing.comp ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w1p w1m))) :=
    (SwarmW09BSegHomotopy.ofStandardHandle sh_123 ((closedD2SegPath u₁p u₁m).prodMk (closedD2SegPath w1p w1m))
      (by rw [swarmPathConcat_zero]; apply Prod.ext
          · change α₁ swarmUnitI0 = closedD2SegPath u₁p u₁m swarmUnitI0; rw [closedD2SegPath_zero, closedD2SegPath_zero]
          · change swarmV5SealSymPushSheetA S hε0 hηM (β₁ swarmUnitI0) true = closedD2SegPath w1p w1m swarmUnitI0
            rw [closedD2SegPath_zero, closedD2SegPath_zero])
      (by rw [swarmPathConcat_one, swarmPathConcat_one]; apply Prod.ext
          · change α₃ swarmUnitI1 = closedD2SegPath u₁p u₁m swarmUnitI1; rw [closedD2SegPath_one, closedD2SegPath_one]
          · change swarmV5SealSymPushSheetA S hε0 hηM (β₃ swarmUnitI1) false = closedD2SegPath w1p w1m swarmUnitI1
            rw [closedD2SegPath_one, closedD2SegPath_one])).map M_A.framing
  let H := ((H₁.trans H₂).trans H₃).trans H_fib
  have hR1 : Set.range H₁.toContinuousMap ⊆ Set.range S.sphere.framing := by
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  have hR2 : Set.range H₂.toContinuousMap ⊆ BigU := by
    change Set.range H₂_raw.toContinuousMap ⊆ BigU
    refine (SwarmW09BSegHomotopy.hConcat_range _ _ _).trans (Set.union_subset ?_ ?_)
    · rintro _ ⟨p, rfl⟩; exact Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
    · refine (SwarmW09BSegHomotopy.hConcat_range _ _ _).trans (Set.union_subset hmid_sub_BigU ?_)
      rintro _ ⟨p, rfl⟩; exact Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))
  have hR3 : Set.range H₃.toContinuousMap ⊆ Set.range M_A.framing := by
    rw [SwarmW09BSegHomotopy.map_range]; exact Set.image_subset_range _ _
  have hR_all : Set.range H.toContinuousMap ⊆ BigU := by
    refine (SwarmW09BSegHomotopy.trans_range _ _).trans (Set.union_subset ?_ (fun x hx => Or.inr hx))
    refine (SwarmW09BSegHomotopy.trans_range _ _).trans (Set.union_subset ?_ (fun x hx => Or.inl (Or.inl (Or.inr (hR3 hx)))))
    exact (SwarmW09BSegHomotopy.trans_range _ _).trans
      (Set.union_subset (fun x hx => Or.inl (Or.inl (Or.inl (hR1 hx)))) hR2)
  have hAvoid_BigU : Disjoint BigU Obs :=
    ((hAvoid_S.union_left hAvoid_MA).union_left hAvoid_rib).union_left hAvoid_fib
  exact ⟨H, hAvoid_BigU.mono_left hR_all, hSmall_all.mono hR_all⟩

end PushoffRibbonHomotopies

#print axioms swarmV5Seal_twoDisc_constOffset_stability_ne
#print axioms swarmV5Seal_twoDisc_constOffset_stability_self
#print axioms swarmV5Seal_symSphere_model_injOn
#print axioms swarmV5Seal_symCapB_sign_eq
#print axioms swarmV5Seal_symCapA_sign_eq
#print axioms swarmV5Seal_sym_pushoff_ribbonB_homotopy
#print axioms swarmV5Seal_sym_pushoff_ribbonA_homotopy

end Poincare4DModern.Core
