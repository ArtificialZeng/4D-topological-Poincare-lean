import Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossBandNecessity4D
import Poincare4DModern.Core.BKKPR15_16_A4_Refutation4D
import Poincare4DModern.Core.BKKPR15_16_A4_RelativeExcision4D
import Poincare4DModern.Core.BKKPR15_16_A4_CliffordModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4ThinSheets4D

/-!
# Core Obstruction, Isometry Transport & Tubing Helpers for `¬ P1AStage4TorusAttachments_piece`

Provides the reusable infrastructure for the unconditional refutation of
`Poincare4DModern.Core.P1AStage4TorusAttachments_piece`:
1. **Universal Circle-Survival & Band-Collision Refutation**
   (`exists_retained_circle_point_of_bandStart_le_quarter`,
    `not_p1aStage4TorusAttachments_piece_of_colliding_circle_fibers`).
2. **Shell Control `r200 = shellControlAt 200` on `Euc4`** and general `IsDeltaEtaOneConnected`
   complement builder from finite `S¹ × Q3Open` boundary tubes.
3. **Orientation-Preserving Isometry `swapShiftEuc4 : Euc4 ≃ᵢ Euc4`**
   `(x, y) ↦ (y + (40, 0), x + (40, 0))` separating Copy 0 (`ball 0 15`) from Copy 1
   (`ball ((40, 0), (40, 0)) 15`) with `det(fderiv) = +1`.
4. **Smooth Band-Inflation Profile `bandInflate`** (`= 1` outside `(39/100, 41/100)`,
   `= 101` at `r = 2/5`, `≥ 1` everywhere) and **Exact `PreparedFramedPipeReplacement` Builder**
   from `SmoothPipeTubingData`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Universal Circle-Survival & Band-Collision Refutation -/

section UniversalBandCollision

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- For ANY `Q : P1APreparedStage3Output_piece η_fill P`, `hCross`, `hAway`, and index `k` with
`Q.bandStart k ≤ 1/4`, the puncture family `C := Q.choosePunctures hCross hAway k` has every
`C.radiusMax j < 3/8` (combining `Q.private_hit_room k`, `C.private_hit_clear`, and `C.half`),
hence its pairwise-disjoint open balls cannot cover the connected semicircle of radius `2/5`
connecting `(2/5, 0)` to `(-2/5, 0)`. Thus there exists a retained parameter point `u : ClosedD2`
with `‖(u : Euc 2)‖ = 2/5` outside every puncture ball `Metric.ball (C.u j) (C.radiusMax j)`. -/
theorem exists_retained_circle_point_of_bandStart_le_quarter
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (k : Q.S.κ) (hband : Q.bandStart k ≤ 1 / 4) :
    let C := Q.choosePunctures hCross hAway k
    ∃ u : ClosedD2, ‖(u : Euc 2)‖ = 2 / 5 ∧
      ∀ j : Fin C.g, C.radiusMax j ≤ ‖(u : Euc 2) - C.u j‖ := by
  intro C
  obtain ⟨x₀, hx₀_eq, _, hx₀_lt, _⟩ := Q.private_hit_room k
  have hrad_lt : ∀ j : Fin C.g, C.radiusMax j < 3 / 8 := fun j => by
    have h1 : C.radiusMax j < ‖(x₀ : Euc 2) - C.u j‖ := C.private_hit_clear x₀ hx₀_eq j
    have h2 : ‖(x₀ : Euc 2) - C.u j‖ ≤ ‖(x₀ : Euc 2)‖ + ‖C.u j‖ := norm_sub_le _ _
    have h3 : ‖C.u j‖ + C.radiusMax j < 1 / 2 := C.half j
    linarith
  let γ : ℝ → Euc 2 := fun θ =>
    WithLp.toLp 2 ![(2 / 5 : ℝ) * Real.cos θ, (2 / 5 : ℝ) * Real.sin θ]
  have hγ_cont : Continuous γ := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul Real.continuous_cos
    · exact continuous_const.mul Real.continuous_sin
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 2 / 5 := fun θ => by
    have hsq : ‖γ θ‖ ^ 2 = (2 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [γ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    nlinarith [norm_nonneg (γ θ)]
  by_contra hcov
  push Not at hcov
  have hS_cov : γ '' Set.Icc (0 : ℝ) Real.pi ⊆ ⋃ j : Fin C.g, Metric.ball (C.u j) (C.radiusMax j) := by
    rintro _ ⟨θ, _, rfl⟩
    let u : ClosedD2 := ⟨γ θ, mem_closedBall_zero_iff.mpr (by rw [hγ_norm θ]; norm_num)⟩
    obtain ⟨j, hj⟩ := hcov u (hγ_norm θ)
    exact mem_iUnion.mpr ⟨j, by rwa [Metric.mem_ball, dist_eq_norm]⟩
  have h0_mem : γ 0 ∈ γ '' Set.Icc (0 : ℝ) Real.pi := ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩
  have hpi_mem : γ Real.pi ∈ γ '' Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, rfl⟩
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp (hS_cov h0_mem)
  let U₁ : Set (Euc 2) := Metric.ball (C.u j₀) (C.radiusMax j₀)
  let U₂ : Set (Euc 2) := ⋃ j : {j : Fin C.g // j ≠ j₀}, Metric.ball (C.u j.1) (C.radiusMax j.1)
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨⟨j, hjne⟩, hxj⟩ := mem_iUnion.mp hx2
    have h1 : ‖x - C.u j₀‖ < C.radiusMax j₀ := by simpa [U₁, Metric.mem_ball, dist_eq_norm] using hx1
    have h2 : ‖x - C.u j‖ < C.radiusMax j := by simpa [Metric.mem_ball, dist_eq_norm] using hxj
    have hgap : C.radiusMax j₀ + C.radiusMax j < ‖C.u j₀ - C.u j‖ := C.gap hjne.symm
    have htri : ‖C.u j₀ - C.u j‖ ≤ ‖x - C.u j₀‖ + ‖x - C.u j‖ := by
      have heq : C.u j₀ - C.u j = -(x - C.u j₀) + (x - C.u j) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  have hS_sub : γ '' Set.Icc (0 : ℝ) Real.pi ⊆ U₁ ∪ U₂ := fun x hx => by
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hS_cov hx)
    by_cases hjj : j = j₀
    · subst hjj; exact Or.inl hxj
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hjj⟩, hxj⟩)
  have hS_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) Real.pi) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hpi_in_U₁ : γ Real.pi ∈ U₁ := by
    rcases hS_sub hpi_mem with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨x, _, hx1, hx2⟩ := hS_conn U₁ U₂ hU₁_open hU₂_open hS_sub
        ⟨γ 0, h0_mem, hj₀⟩ ⟨γ Real.pi, hpi_mem, h2⟩
      exact Set.disjoint_left.mp hdisj hx1 hx2
  have hd0 : ‖γ 0 - C.u j₀‖ < C.radiusMax j₀ := by simpa [U₁, Metric.mem_ball, dist_eq_norm] using hj₀
  have hdpi : ‖γ Real.pi - C.u j₀‖ < C.radiusMax j₀ := by
    simpa [U₁, Metric.mem_ball, dist_eq_norm] using hpi_in_U₁
  have hdiff : ‖γ 0 - γ Real.pi‖ = 4 / 5 := by
    have hsq : ‖γ 0 - γ Real.pi‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [γ, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
      norm_num
    nlinarith [norm_nonneg (γ 0 - γ Real.pi)]
  have htri : ‖γ 0 - γ Real.pi‖ ≤ ‖γ 0 - C.u j₀‖ + ‖γ Real.pi - C.u j₀‖ := by
    have heq : γ 0 - γ Real.pi = (γ 0 - C.u j₀) - (γ Real.pi - C.u j₀) := by abel
    rw [heq]; exact norm_sub_le _ _
  linarith [hrad_lt j₀]

/-- **Universal Band-Collision Refutation**:
If any `Q : P1APreparedStage3Output_piece η_fill P` satisfies `Q.CrossGeneric`, `Q.BadCentral`,
and possesses two distinct Whitney indices `k₀ ≠ k₁` with `Q.bandStart ≤ 1/4` whose normal
fibers over every pair `(u₀, u₁) ∈ S(0, 2/5) × S(0, 2/5)` intersect, then
`P1AStage4TorusAttachments_piece` is unconditionally **FALSE**. -/
theorem not_p1aStage4TorusAttachments_piece_of_colliding_circle_fibers
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (k₀ k₁ : Q.S.κ) (hne : k₀ ≠ k₁)
    (hb₀ : Q.bandStart k₀ ≤ 1 / 4) (hb₁ : Q.bandStart k₁ ≤ 1 / 4)
    (hcollide : ∀ (u₀ u₁ : ClosedD2), ‖(u₀ : Euc 2)‖ = 2 / 5 → ‖(u₁ : Euc 2)‖ = 2 / 5 →
      ∃ v₀ v₁ : ClosedD2, (Q.S.whitney k₀).framing (u₀, v₀) = (Q.S.whitney k₁).framing (u₁, v₁)) :
    ¬ P1AStage4TorusAttachments_piece := by
  intro hTorus
  have hpw := stage4_piece_requires_extended_band_pairwise_v3 hTorus Q hCross hAway hne
  obtain ⟨u₀, hu₀_norm, hu₀_ret⟩ :=
    exists_retained_circle_point_of_bandStart_le_quarter Q hCross hAway k₀ hb₀
  obtain ⟨u₁, hu₁_norm, hu₁_ret⟩ :=
    exists_retained_circle_point_of_bandStart_le_quarter Q hCross hAway k₁ hb₁
  obtain ⟨v₀, v₁, hEq⟩ := hcollide u₀ u₁ hu₀_norm hu₁_norm
  have hmem₀ : (Q.S.whitney k₀).framing (u₀, v₀) ∈
      (Q.S.whitney k₀).framing '' {p : StandardHandle |
        (1 + 2 * Q.bandStart k₀) / 4 ≤ ‖(p.1 : Euc 2)‖ ∧
        ∀ j : Fin (Q.choosePunctures hCross hAway k₀).g,
          (Q.choosePunctures hCross hAway k₀).radiusMax j ≤
            ‖(p.1 : Euc 2) - (Q.choosePunctures hCross hAway k₀).u j‖} :=
    ⟨(u₀, v₀), ⟨by linarith, hu₀_ret⟩, rfl⟩
  have hmem₁ : (Q.S.whitney k₀).framing (u₀, v₀) ∈
      (Q.S.whitney k₁).framing '' {p : StandardHandle |
        (1 + 2 * Q.bandStart k₁) / 4 ≤ ‖(p.1 : Euc 2)‖ ∧
        ∀ j : Fin (Q.choosePunctures hCross hAway k₁).g,
          (Q.choosePunctures hCross hAway k₁).radiusMax j ≤
            ‖(p.1 : Euc 2) - (Q.choosePunctures hCross hAway k₁).u j‖} :=
    ⟨(u₁, v₁), ⟨by linarith, hu₁_ret⟩, hEq.symm⟩
  exact Set.disjoint_left.mp hpw hmem₀ hmem₁

end UniversalBandCollision

/-! ## Section 2: Shell Control `r200` & Complement `1`-Connectedness on `Euc4` -/

section ShellControlR200

/-- Proper continuous control function `r200(z) = max(0, ‖z‖ - 200)` on `Euc4`, vanishing
identically on `Metric.closedBall 0 200`. -/
def r200 : Euc4 → HalfLine := shellControlAt 200

lemma r200_radius_pos : (0 : ℝ) < 200 := by norm_num

lemma continuous_r200 : Continuous r200 := continuous_shellControlAt 200

lemma proper_r200 : Filter.Tendsto r200 (Filter.cocompact Euc4) (Filter.cocompact HalfLine) :=
  proper_shellControlAt 200

lemma hasControlDiameter_r200_of_subset_closedBall (δ : ControlRadius) {S : Set Euc4}
    (hS : S ⊆ Metric.closedBall (0 : Euc4) 200) :
    HasControlDiameter r200 δ S :=
  hasControlDiameter_shellControlAt_of_subset_closedBall δ hS

lemma isDeltaOneConnected_r200 (δ : ControlRadius) : IsDeltaOneConnected r200 δ :=
  isDeltaOneConnected_shellControlAt 200 r200_radius_pos δ

private lemma isPreconnected_univ_boundaryS1_swarm : IsPreconnected (Set.univ : Set BoundaryS1) := by
  let g : ℝ → BoundaryS1 := fun t =>
    ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], by
      rw [BoundaryS1, mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Real.cos_sq_add_sin_sq t
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc 2)]⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hsurj : Set.range g = Set.univ := by
    ext ⟨u, hu⟩; simp only [mem_range, mem_univ, iff_true]
    have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hn : ‖u‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    let c : ℂ := ⟨u 0, u 1⟩
    have hc_norm : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      change Real.sqrt (u 0 * u 0 + u 1 * u 1) = 1
      have : u 0 * u 0 + u 1 * u 1 = 1 := by nlinarith
      rw [this, Real.sqrt_one]
    refine ⟨Complex.arg c, Subtype.ext ?_⟩
    ext i; fin_cases i
    · change Real.cos (Complex.arg c) = u 0
      rw [Complex.cos_arg (by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm),
        hc_norm, div_one]
    · change Real.sin (Complex.arg c) = u 1
      rw [Complex.sin_arg, hc_norm, div_one]
  rw [← hsurj, ← Set.image_univ]
  exact isPreconnected_univ.image g hg_cont.continuousOn

private lemma hasControlDiameter_of_range_Icc_boundaryS1_swarm {X : Type*} [TopologicalSpace X]
    {r : X → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    (γ : C(BoundaryS1, X)) (hγ : HasControlDiameter r δ (Set.range γ))
    (F : C(ClosedD2, X)) (z_min z_max : BoundaryS1)
    (hF_bounds : ∀ x : ClosedD2, (r (γ z_min)).1 ≤ (r (F x)).1 ∧ (r (F x)).1 ≤ (r (γ z_max)).1) :
    HasControlDiameter r δ (Set.range F) := by
  have hpre : IsPreconnected (Set.range (fun z : BoundaryS1 => (r (γ z)).1)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ_boundaryS1_swarm.image _
      (continuous_subtype_val.comp (hr.comp γ.continuous)).continuousOn
  have hIcc : Set.Icc (r (γ z_min)).1 (r (γ z_max)).1 ⊆
      Set.range (fun z : BoundaryS1 => (r (γ z)).1) :=
    hpre.Icc_subset ⟨z_min, rfl⟩ ⟨z_max, rfl⟩
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  obtain ⟨z₁, hz₁⟩ := hIcc (hF_bounds x₁)
  obtain ⟨z₂, hz₂⟩ := hIcc (hF_bounds x₂)
  rw [← (Subtype.ext hz₁ : r (γ z₁) = r (F x₁)), ← (Subtype.ext hz₂ : r (γ z₂) = r (F x₂))]
  exact hγ (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩

/-- General complement `1`-connectedness on `Euc4 \ (∅ ∪ ⋃ i, range (b i).map)` for `r200`,
given any finite family of boundaries inside `Metric.ball 0 200` admitting arbitrarily thin
pairwise-disjoint open `S¹ × Q3Open (1 + 1/64)` collar tubes inside `Metric.closedBall 0 200`. -/
theorem one_connected_compl_all_r200_of_tubes
    {ι : Type} [Finite ι]
    (b : ι → FramedDiskBoundary Euc4 (∅ : Set Euc4))
    (hb_ball : ∀ i, Set.range (b i).map ⊆ Metric.ball (0 : Euc4) 200)
    (htubes : ∀ d_gap : ℝ, 0 < d_gap →
      ∃ tube : ι → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) → Euc4,
        (∀ i, Topology.IsOpenEmbedding (tube i)) ∧
        Pairwise (Disjoint on fun i => Set.range (tube i)) ∧
        (∀ i, Set.range (tube i) ⊆ Metric.closedBall (0 : Euc4) 200) ∧
        (∀ i, Set.range (b i).map ⊆
          tube i '' {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}) ∧
        (∀ i (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), Outer.q3Gauge p.2.1 ≤ 1 →
          ∃ q : attachingRegion, dist (tube i p) ((b i).map q) < d_gap))
    (ρ : ControlRadius) :
    IsDeltaEtaOneConnected
      (fun x : {y : Euc4 // y ∉ (∅ : Set Euc4) ∪ ⋃ i : ι, Set.range (b i).map} => r200 x.1)
      (chainControlRadius ρ 2 (by omega)) ρ := by
  classical
  let B : Set Euc4 := (∅ : Set Euc4) ∪ ⋃ i : ι, Set.range (b i).map
  let rSub : {y : Euc4 // y ∉ B} → HalfLine := fun x => r200 x.1
  have hrSub_cont : Continuous rSub := continuous_r200.comp continuous_subtype_val
  intro γ hγ_small
  have hcptS1 : CompactSpace BoundaryS1 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hneS1 : (Set.univ : Set BoundaryS1).Nonempty := ⟨basePointS1, mem_univ _⟩
  let γM : C(BoundaryS1, Euc4) := ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  let fR : BoundaryS1 → ℝ := fun z => (rSub (γ z)).1
  have hfR_cont : Continuous fR := continuous_subtype_val.comp (hrSub_cont.comp γ.continuous)
  obtain ⟨z_min, _, hz_min⟩ := isCompact_univ.exists_isMinOn hneS1 hfR_cont.continuousOn
  obtain ⟨z_max, _, hz_max⟩ := isCompact_univ.exists_isMaxOn hneS1 hfR_cont.continuousOn
  by_cases hmin0 : fR z_min = 0
  · let projS1 : {x : ClosedD2 // (x : Euc 2) ≠ 0} → BoundaryS1 := fun x =>
      ⟨‖(x.1 : Euc 2)‖⁻¹ • (x.1 : Euc 2), by
        rw [BoundaryS1, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr x.2), inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
    have hproj_cont : Continuous projS1 :=
      (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
        fun x => norm_ne_zero_iff.mpr x.2).smul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    let D0_fun : ClosedD2 → Euc4 := fun x =>
      if hx : (x : Euc 2) = 0 then 0 else ‖(x : Euc 2)‖ • γM (projS1 ⟨x, hx⟩)
    obtain ⟨Mγ, hMγ⟩ := isCompact_univ.exists_bound_of_continuousOn (f := γM) γM.continuous.continuousOn
    have hD0_cont : Continuous D0_fun := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx0 : (x : Euc 2) = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        let M1 : ℝ := max Mγ 1
        have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        refine ⟨ε / M1, div_pos hε hM1, fun y hy => ?_⟩
        have hDx0 : D0_fun x = 0 := by dsimp [D0_fun]; rw [dite_eq_left hx0]
        rw [hDx0, dist_zero_right]
        dsimp [D0_fun]
        by_cases hy0 : (y : Euc 2) = 0
        · rw [dite_eq_left hy0, norm_zero]; exact hε
        · rw [dite_eq_right hy0, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hy_lt : ‖(y : Euc 2)‖ < ε / M1 := by
            simpa [Subtype.dist_eq, hx0, dist_zero_right] using hy
          have hγle : ‖γM (projS1 ⟨y, hy0⟩)‖ ≤ M1 := (hMγ _ (mem_univ _)).trans (le_max_left _ _)
          calc ‖(y : Euc 2)‖ * ‖γM (projS1 ⟨y, hy0⟩)‖
              ≤ ‖(y : Euc 2)‖ * M1 := mul_le_mul_of_nonneg_left hγle (norm_nonneg _)
            _ < (ε / M1) * M1 := mul_lt_mul_of_pos_right hy_lt hM1
            _ = ε := div_mul_cancel₀ ε hM1.ne'
      · let U : Set ClosedD2 := {y : ClosedD2 | (y : Euc 2) ≠ 0}
        have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
        have hContOn : ContinuousOn D0_fun U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hg : Continuous (fun y : U => ‖(y.1 : Euc 2)‖ • γM (projS1 y)) :=
            (continuous_subtype_val.comp continuous_subtype_val).norm.smul
              (γM.continuous.comp hproj_cont)
          convert hg using 1
          funext y; dsimp [Set.domRestrict, D0_fun]; exact dite_eq_right y.2
        exact hContOn.continuousAt (hU_open.mem_nhds hx0)
    let D0 : C(ClosedD2, Euc4) := ⟨D0_fun, hD0_cont⟩
    have hD0_bdy : ∀ z : BoundaryS1, D0 (boundaryS1ToD2 z) = γM z := fun z => by
      have hz1 : ‖((boundaryS1ToD2 z) : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hne : ((boundaryS1ToD2 z) : Euc 2) ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hz1; norm_num at hz1
      have hproj_eq : projS1 ⟨boundaryS1ToD2 z, hne⟩ = z := by
        apply Subtype.ext
        change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2)
        rw [norm_eq_one_of_boundaryS1 z, inv_one, one_smul]
      change D0_fun (boundaryS1ToD2 z) = γM z
      dsimp [D0_fun]; rw [dite_eq_right hne, hz1, one_smul, hproj_eq]
    have hD0_le : ∀ x : ClosedD2, (r200 (D0 x)).1 ≤ fR z_max := fun x => by
      change (r200 (D0_fun x)).1 ≤ fR z_max
      dsimp [D0_fun]
      by_cases hx0 : (x : Euc 2) = 0
      · rw [dite_eq_left hx0]
        have h0 : (r200 0).1 = 0 :=
          congrArg Subtype.val (shellControlAt_eq_zero_of_norm_le (by rw [norm_zero]; norm_num))
        rw [h0]; exact (rSub (γ z_max)).2
      · rw [dite_eq_right hx0]
        set z := projS1 ⟨x, hx0⟩
        have hnorm_le : ‖‖(x : Euc 2)‖ • γM z‖ ≤ ‖γM z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_closedD2 x)
        have hle_z : (r200 (‖(x : Euc 2)‖ • γM z)).1 ≤ fR z :=
          max_le_max_left 0 (sub_le_sub_right hnorm_le (200 : ℝ))
        exact hle_z.trans (hz_max (mem_univ z))
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    have hB_cpt : IsCompact B := by
      dsimp [B]; rw [empty_union]
      exact isCompact_iUnion fun i => isCompact_range (b i).isEmbedding.continuous
    have hγM_cpt : IsCompact (Set.range γM) := isCompact_range γM.continuous
    have hγM_disj_B : Disjoint (Set.range γM) B := by
      rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hzB; exact (γ z).2 hzB
    have hd_gap_ex : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Set.range γM, ∀ w ∈ B, d ≤ dist y w := by
      by_cases hBne : B.Nonempty
      · obtain ⟨y0, hy0, hmin⟩ :=
          hγM_cpt.exists_isMinOn ⟨γM basePointS1, basePointS1, rfl⟩
            (Metric.continuous_infDist_pt B).continuousOn
        have hpos : 0 < Metric.infDist y0 B :=
          (hB_cpt.isClosed.notMem_iff_infDist_pos hBne).mp (Set.disjoint_left.mp hγM_disj_B hy0)
        exact ⟨Metric.infDist y0 B, hpos, fun y hy w hw =>
          (hmin hy).trans (Metric.infDist_le_dist_of_mem hw)⟩
      · exact ⟨1, zero_lt_one, fun _ _ w hw => False.elim (hBne ⟨w, hw⟩)⟩
    obtain ⟨d_gap, hd_gap_pos, hd_gap⟩ := hd_gap_ex
    obtain ⟨tube, htube_oe, htube_pw, htube_ball, htube_cov, htube_close⟩ := htubes d_gap hd_gap_pos
    let Core : ι → Set Euc4 := fun i =>
      tube i '' {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}
    have hB_sub_Core : B ⊆ ⋃ i : ι, Core i := by
      rintro x (hx | hx)
      · exact False.elim hx
      · rcases mem_iUnion.mp hx with ⟨i, hxi⟩
        exact mem_iUnion.mpr ⟨i, htube_cov i hxi⟩
    have hD0_bdy_disj : Disjoint (Set.range (fun z : BoundaryS1 => D0 (boundaryS1ToD2 z)))
        (⋃ i : ι, Core i) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ hmem
      dsimp only at hmem
      rw [hD0_bdy z] at hmem
      rcases mem_iUnion.mp hmem with ⟨i, p, hp_le, hEq⟩
      obtain ⟨q, hlt⟩ := htube_close i p hp_le
      have hge := hd_gap (γM z) ⟨z, rfl⟩ ((b i).map q) (Or.inr (mem_iUnion.mpr ⟨i, q, rfl⟩))
      rw [hEq] at hlt
      linarith
    obtain ⟨E, hE_disj, hE_bdy, hE_move⟩ :=
      Outer.exists_disc_avoid_codim3_circleTubes_4d tube htube_oe htube_pw
        (locallyFinite_of_finite _) D0 hD0_bdy_disj
    have hE_notB : ∀ x : ClosedD2, E x ∉ B := fun x hxB =>
      Set.disjoint_left.mp hE_disj ⟨x, rfl⟩ (hB_sub_Core hxB)
    let E_sub : C(ClosedD2, {y : Euc4 // y ∉ B}) :=
      ⟨fun x => ⟨E x, hE_notB x⟩, E.continuous.subtype_mk hE_notB⟩
    refine ⟨E_sub, fun z => Subtype.ext ((hE_bdy z).trans (hD0_bdy z)), ?_⟩
    have hdiam_chain : HasControlDiameter rSub (chainControlRadius ρ 2 (by omega)) (Set.range E_sub) :=
      hasControlDiameter_of_range_Icc_boundaryS1_swarm hrSub_cont γ hγ_small E_sub z_min z_max fun x => by
        refine ⟨?_, ?_⟩
        · change fR z_min ≤ (r200 (E x)).1
          rw [hmin0]; exact (r200 (E x)).2
        · change (r200 (E x)).1 ≤ fR z_max
          rcases hE_move x with hEq | ⟨k, _, hEk⟩
          · rw [hEq]; exact hD0_le x
          · have hmem : E x ∈ Metric.closedBall (0 : Euc4) 200 := htube_ball k hEk
            have h0 : (r200 (E x)).1 = 0 :=
              congrArg Subtype.val (shellControlAt_eq_zero_of_norm_le
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem))
            rw [h0]; exact (rSub (γ z_max)).2
    exact hasControlDiameter_mono_radius (fun t => chainControlRadius_le_self ρ (by omega) t) hdiam_chain
  · have hmin_pos : 0 < fR z_min := lt_of_le_of_ne (rSub (γ z_min)).2 (Ne.symm hmin0)
    have hγ_shell : ∀ z : BoundaryS1,
        200 + fR z_min ≤ ‖γM z‖ ∧ ‖γM z‖ ≤ 200 + fR z_max := fun z => by
      have hge : fR z_min ≤ fR z := hz_min (mem_univ z)
      have hle : fR z ≤ fR z_max := hz_max (mem_univ z)
      have hpos_z : 0 < fR z := lt_of_lt_of_le hmin_pos hge
      have hmax_eq : fR z = ‖γM z‖ - 200 := by
        dsimp [fR, rSub, γM, r200, shellControlAt] at hpos_z ⊢
        rcases le_total 0 (‖(γ z).1‖ - 200) with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hpos_z; exact False.elim (lt_irrefl 0 hpos_z)
      exact ⟨by linarith, by linarith⟩
    have hmin_le_max : fR z_min ≤ fR z_max := hz_min (mem_univ z_max)
    obtain ⟨F_raw, hF_bdy, hF_shell⟩ := exists_spherical_shell_nullhomotopy_euc4
      (by linarith : (0 : ℝ) < 200 + fR z_min) (by linarith) γM hγ_shell
    have hF_notB : ∀ x : ClosedD2, F_raw x ∉ B := fun x hxB => by
      have hlt : ‖F_raw x‖ < 200 := by
        rcases hxB with hx | hx
        · exact False.elim hx
        · rcases mem_iUnion.mp hx with ⟨i, hxi⟩
          simpa [Metric.mem_ball, dist_zero_right] using hb_ball i hxi
      linarith [(hF_shell x).1]
    let F_sub : C(ClosedD2, {y : Euc4 // y ∉ B}) :=
      ⟨fun x => ⟨F_raw x, hF_notB x⟩, F_raw.continuous.subtype_mk hF_notB⟩
    refine ⟨F_sub, fun z => Subtype.ext (hF_bdy z), ?_⟩
    have hdiam_chain : HasControlDiameter rSub (chainControlRadius ρ 2 (by omega)) (Set.range F_sub) :=
      hasControlDiameter_of_range_Icc_boundaryS1_swarm hrSub_cont γ hγ_small F_sub z_min z_max fun x => by
        have hnorm := hF_shell x
        have hpos_x : 0 ≤ ‖F_raw x‖ - 200 := by linarith
        have hrx : (r200 (F_raw x)).1 = ‖F_raw x‖ - 200 := max_eq_right hpos_x
        change fR z_min ≤ (r200 (F_raw x)).1 ∧ (r200 (F_raw x)).1 ≤ fR z_max
        rw [hrx]; exact ⟨by linarith, by linarith⟩
    exact hasControlDiameter_mono_radius (fun t => chainControlRadius_le_self ρ (by omega) t) hdiam_chain

end ShellControlR200

/-! ## Section 3: Orientation-Preserving Isometry `swapShiftEuc4 : Euc4 ≃ᵢ Euc4` -/

section SwapShiftIsometry

/-- Constant shift `(40, 0) ∈ Euc 2` separating Copy 0 (`ball 0 15`) from Copy 1
(`ball ((40, 0), (40, 0)) 15`). -/
def swapShiftVec : Euc 2 := WithLp.toLp 2 ![(40 : ℝ), 0]

/-- Orientation-preserving isometry `Φ(x, y) = (y + (40, 0), x + (40, 0))` of `Euc4`. -/
def swapShiftFun (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 2 + 40, z 3, z 0 + 40, z 1]

/-- Inverse of `swapShiftFun`. -/
def swapShiftInvFun (w : Euc4) : Euc4 :=
  WithLp.toLp 2 ![w 2 - 40, w 3, w 0 - 40, w 1]

lemma swapShiftFun_eq_prod (z : Euc4) :
    swapShiftFun z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).2 + swapShiftVec,
      (euc4ToEuc2Prod z).1 + swapShiftVec) := by
  ext i; fin_cases i <;>
    simp [swapShiftFun, swapShiftVec, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2]

lemma swapShiftFun_leftInv (z : Euc4) : swapShiftInvFun (swapShiftFun z) = z := by
  ext i; fin_cases i <;> simp [swapShiftFun, swapShiftInvFun]

lemma swapShiftFun_rightInv (w : Euc4) : swapShiftFun (swapShiftInvFun w) = w := by
  ext i; fin_cases i <;> simp [swapShiftFun, swapShiftInvFun]

/-- `swapShiftFun` as a genuine `IsometryEquiv` `Euc4 ≃ᵢ Euc4`. -/
def swapShiftEuc4 : Euc4 ≃ᵢ Euc4 where
  toFun := swapShiftFun
  invFun := swapShiftInvFun
  left_inv := swapShiftFun_leftInv
  right_inv := swapShiftFun_rightInv
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖swapShiftFun a - swapShiftFun b‖ ^ 2 = ‖a - b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [swapShiftFun, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    nlinarith [norm_nonneg (swapShiftFun a - swapShiftFun b), norm_nonneg (a - b)]

lemma contDiff_swapShiftEuc4 : ContDiff ℝ ∞ (swapShiftEuc4 : Euc4 → Euc4) := by
  change ContDiff ℝ ∞ swapShiftFun
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.add contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.add contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff

lemma contDiff_swapShiftEuc4_symm : ContDiff ℝ ∞ (swapShiftEuc4.symm : Euc4 → Euc4) := by
  change ContDiff ℝ ∞ swapShiftInvFun
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff

/-- Explicit constant linear derivative of `swapShiftEuc4`. -/
def swapShiftDerivCLE : Euc4 →L[ℝ] Euc4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)])

lemma hasFDerivAt_swapShiftEuc4 (p : Euc4) :
    HasFDerivAt (swapShiftEuc4 : Euc4 → Euc4) swapShiftDerivCLE p := by
  change HasFDerivAt swapShiftFun swapShiftDerivCLE p
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hasFDerivAt_pi.mpr fun i => ?_)
  fin_cases i
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt (x := p)).add
      (hasFDerivAt_const (40 : ℝ) p)
    rw [add_zero] at h; exact h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
  · have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt (x := p)).add
      (hasFDerivAt_const (40 : ℝ) p)
    rw [add_zero] at h; exact h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt

lemma det_fderiv_swapShiftEuc4 (p : Euc4) :
    LinearMap.det (fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) p).toLinearMap = 1 := by
  rw [(hasFDerivAt_swapShiftEuc4 p).fderiv]
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b swapShiftDerivCLE.toLinearMap =
      !![(0 : ℝ), 0, 1, 0;
         0, 0, 0, 1;
         1, 0, 0, 0;
         0, 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, swapShiftDerivCLE, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

lemma bijective_fderiv_swapShiftEuc4 (p : Euc4) :
    Function.Bijective (fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) p) := by
  have h1 := contDiff_swapShiftEuc4.differentiable (by simp) p
  have h2 := contDiff_swapShiftEuc4_symm.differentiable (by simp) (swapShiftEuc4 p)
  have hcomp : (fderiv ℝ (swapShiftEuc4.symm : Euc4 → Euc4) (swapShiftEuc4 p)).comp
      (fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) p) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp p h2 h1,
      show (swapShiftEuc4.symm : Euc4 → Euc4) ∘ swapShiftEuc4 = id from funext swapShiftFun_leftInv,
      fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) p) := fun v₁ v₂ hv => by
    have hL := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hcomp
    have hR := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hL hR
    rw [← hL, ← hR, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma swapShiftEuc4_norm_fst_gt {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 15) :
    25 < ‖(euc4ToEuc2Prod (swapShiftEuc4 z)).1‖ := by
  have h15 : ‖z‖ < 15 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz2 : |z 2| < 15 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2) h15
  have hfst0 : (euc4ToEuc2Prod (swapShiftEuc4 z)).1 0 = z 2 + 40 := rfl
  have hle : |(euc4ToEuc2Prod (swapShiftEuc4 z)).1 0| ≤ ‖(euc4ToEuc2Prod (swapShiftEuc4 z)).1‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod (swapShiftEuc4 z)).1 0
  rw [hfst0] at hle
  linarith [(abs_lt.mp hz2).1, le_abs_self (z 2 + 40)]

lemma swapShiftEuc4_norm_snd_gt {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 15) :
    25 < ‖(euc4ToEuc2Prod (swapShiftEuc4 z)).2‖ := by
  have h15 : ‖z‖ < 15 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz0 : |z 0| < 15 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0) h15
  have hsnd0 : (euc4ToEuc2Prod (swapShiftEuc4 z)).2 0 = z 0 + 40 := rfl
  have hle : |(euc4ToEuc2Prod (swapShiftEuc4 z)).2 0| ≤ ‖(euc4ToEuc2Prod (swapShiftEuc4 z)).2‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (euc4ToEuc2Prod (swapShiftEuc4 z)).2 0
  rw [hsnd0] at hle
  linarith [(abs_lt.mp hz0).1, le_abs_self (z 0 + 40)]

lemma swapShiftEuc4_disjoint_ball15 :
    Disjoint (Metric.ball (0 : Euc4) 15) (swapShiftEuc4 '' Metric.ball (0 : Euc4) 15) := by
  rw [Set.disjoint_left]
  rintro x hx0 ⟨y, hy, rfl⟩
  have h1 : 25 < ‖(euc4ToEuc2Prod (swapShiftEuc4 y)).1‖ := swapShiftEuc4_norm_fst_gt hy
  have h2 : ‖(euc4ToEuc2Prod (swapShiftEuc4 y)).1‖ ≤ ‖swapShiftEuc4 y‖ := by
    have hsq : ‖(euc4ToEuc2Prod (swapShiftEuc4 y)).1‖ ^ 2 ≤ ‖swapShiftEuc4 y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (swapShiftEuc4 y 2), sq_nonneg (swapShiftEuc4 y 3)]
    nlinarith [norm_nonneg (euc4ToEuc2Prod (swapShiftEuc4 y)).1, norm_nonneg (swapShiftEuc4 y)]
  have h3 : ‖swapShiftEuc4 y‖ < 15 := by simpa [Metric.mem_ball, dist_zero_right] using hx0
  linarith

lemma swapShiftEuc4_subset_ball200 {z : Euc4} (hz : ‖z‖ ≤ 120) :
    swapShiftEuc4 z ∈ Metric.ball (0 : Euc4) 200 := by
  rw [Metric.mem_ball, dist_zero_right]
  have h0 : ‖swapShiftEuc4 0‖ ≤ 60 := by
    have hsq : ‖swapShiftEuc4 0‖ ^ 2 = 3200 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      change ‖(0 : ℝ) + 40‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ) + 40‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = 3200
      norm_num
    nlinarith [norm_nonneg (swapShiftEuc4 0)]
  have hd : ‖swapShiftEuc4 z - swapShiftEuc4 0‖ = ‖z‖ := by
    simpa [dist_eq_norm] using swapShiftEuc4.dist_eq z 0
  have htri : ‖swapShiftEuc4 z‖ ≤ ‖swapShiftEuc4 z - swapShiftEuc4 0‖ + ‖swapShiftEuc4 0‖ := by
    have h := norm_add_le (swapShiftEuc4 z - swapShiftEuc4 0) (swapShiftEuc4 0)
    rwa [sub_add_cancel] at h
  linarith

/-- `swapShiftEuc4` preserves `IsManifoldTransverseAt 4` for smooth 2D sheets in `Euc4`. -/
lemma swapShiftEuc4_preserves_transverse {α β : Euc 2 → Euc4}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) {x y : Euc 2}
    (ht : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 (swapShiftEuc4 ∘ α) (swapShiftEuc4 ∘ β) x y := by
  intro heq
  have hxy : α x = β y := swapShiftEuc4.injective heq
  have hspan := ht hxy
  have hda : DifferentiableAt ℝ α x := hα.differentiable (by simp) x
  have hdb : DifferentiableAt ℝ β y := hβ.differentiable (by simp) y
  have hdφ : DifferentiableAt ℝ (swapShiftEuc4 : Euc4 → Euc4) (α x) :=
    contDiff_swapShiftEuc4.differentiable (by simp) (α x)
  have hdφ' : DifferentiableAt ℝ (swapShiftEuc4 : Euc4 → Euc4) (β y) := hxy ▸ hdφ
  change LinearMap.range (fderiv ℝ ((OpenPartialHomeomorph.refl Euc4) ∘ swapShiftEuc4 ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ ((OpenPartialHomeomorph.refl Euc4) ∘ swapShiftEuc4 ∘ β) y).toLinearMap = ⊤
  have h1 : (OpenPartialHomeomorph.refl Euc4 : Euc4 → Euc4) ∘ swapShiftEuc4 ∘ α =
      (swapShiftEuc4 : Euc4 → Euc4) ∘ α := rfl
  have h2 : (OpenPartialHomeomorph.refl Euc4 : Euc4 → Euc4) ∘ swapShiftEuc4 ∘ β =
      (swapShiftEuc4 : Euc4 → Euc4) ∘ β := rfl
  rw [h1, h2, fderiv_comp x hdφ hda, fderiv_comp y hdφ' hdb, hxy]
  change LinearMap.range ((fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) (β y)).toLinearMap.comp
      (fderiv ℝ α x).toLinearMap) ⊔
    LinearMap.range ((fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) (β y)).toLinearMap.comp
      (fderiv ℝ β y).toLinearMap) = ⊤
  rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup]
  have hspan' : LinearMap.range (fderiv ℝ α x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ β y).toLinearMap = ⊤ := hspan
  rw [hspan', Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (bijective_fderiv_swapShiftEuc4 (β y)).2

/-- `swapShiftEuc4` preserves `manifoldTransverseSign4D a4Euc4Orientation` (since `det = +1`). -/
lemma swapShiftEuc4_preserves_sign {α β : Euc 2 → Euc4}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) {x y : Euc 2} (hxy : α x = β y) :
    manifoldTransverseSign4D a4Euc4Orientation (swapShiftEuc4 ∘ α) (swapShiftEuc4 ∘ β) x y =
      manifoldTransverseSign4D a4Euc4Orientation α β x y := by
  have hda : DifferentiableAt ℝ α x := hα.differentiable (by simp) x
  have hdb : DifferentiableAt ℝ β y := hβ.differentiable (by simp) y
  have hdφ : DifferentiableAt ℝ (swapShiftEuc4 : Euc4 → Euc4) (α x) :=
    contDiff_swapShiftEuc4.differentiable (by simp) (α x)
  have hdφ' : DifferentiableAt ℝ (swapShiftEuc4 : Euc4 → Euc4) (β y) := hxy ▸ hdφ
  have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (swapShiftEuc4 (α x))) ∘ (swapShiftEuc4 ∘ α))
      ((chartAt Euc4 (swapShiftEuc4 (α x))) ∘ (swapShiftEuc4 ∘ β)) x y =
      (fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) (α x)).comp
        (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [transverseDiffMap, ContinuousLinearMap.comp_apply, add_apply]
    have h1 : (chartAt Euc4 (swapShiftEuc4 (α x)) : Euc4 → Euc4) ∘ swapShiftEuc4 ∘ α =
        (swapShiftEuc4 : Euc4 → Euc4) ∘ α := rfl
    have h2 : (chartAt Euc4 (swapShiftEuc4 (α x)) : Euc4 → Euc4) ∘ swapShiftEuc4 ∘ β =
        (swapShiftEuc4 : Euc4 → Euc4) ∘ β := rfl
    have h3 : (chartAt Euc4 (α x) : Euc4 → Euc4) ∘ α = α := rfl
    have h4 : (chartAt Euc4 (α x) : Euc4 → Euc4) ∘ β = β := rfl
    rw [h1, h2, h3, h4, fderiv_comp x hdφ hda, fderiv_comp y hdφ' hdb, hxy,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
  unfold manifoldTransverseSign4D
  dsimp only
  change a4Euc4Orientation.chartSign (chartAt Euc4 (swapShiftEuc4 (α x))) (swapShiftEuc4 (α x)) *
      transverseSign (show 2 + 2 = 4 by norm_num)
        ((chartAt Euc4 (swapShiftEuc4 (α x))) ∘ (swapShiftEuc4 ∘ α))
        ((chartAt Euc4 (swapShiftEuc4 (α x))) ∘ (swapShiftEuc4 ∘ β)) x y =
    a4Euc4Orientation.chartSign (chartAt Euc4 (α x)) (α x) *
      transverseSign (show 2 + 2 = 4 by norm_num)
        ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y
  rw [a4Euc4Orientation_chartAt_eq_one, a4Euc4Orientation_chartAt_eq_one, one_mul, one_mul]
  unfold transverseSign
  rw [htd]
  have hdet : LinearMap.det
      ((fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) (α x)).comp
        (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y)).toLinearMap =
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y).toLinearMap := by
    change LinearMap.det ((fderiv ℝ (swapShiftEuc4 : Euc4 → Euc4) (α x)).toLinearMap.comp _) = _
    rw [LinearMap.det_comp, det_fderiv_swapShiftEuc4, one_mul]
  rw [hdet]

end SwapShiftIsometry

/-! ## Section 4: Smooth Band-Inflation Profile `bandInflate` -/

section BandInflation

/-- Smooth radial inflation factor `λ(r) = 1 + 100 * smoothTransition(1 - 10000 * (r - 2/5)^2)`:
- `λ(r) = 1` for `|r - 2/5| ≥ 1/100` (in particular for all `r ≤ 39/100` and all `r ≥ 41/100`),
- `λ(2/5) = 101`,
- `1 ≤ λ(r) ≤ 101` everywhere,
- `u ↦ λ(‖u‖)` is globally `ContDiff ℝ ∞` on `Euc 2` (constant `1` on `Metric.ball 0 (39/100)`!). -/
def bandInflate (r : ℝ) : ℝ :=
  1 + 100 * Real.smoothTransition (1 - 10000 * (r - 2 / 5) ^ 2)

lemma bandInflate_ge_one (r : ℝ) : 1 ≤ bandInflate r := by
  unfold bandInflate
  have h0 := Real.smoothTransition.nonneg (1 - 10000 * (r - 2 / 5) ^ 2)
  linarith

lemma bandInflate_pos (r : ℝ) : 0 < bandInflate r := by linarith [bandInflate_ge_one r]

lemma bandInflate_le (r : ℝ) : bandInflate r ≤ 101 := by
  unfold bandInflate
  have h1 := Real.smoothTransition.le_one (1 - 10000 * (r - 2 / 5) ^ 2)
  linarith

lemma bandInflate_two_fifths : bandInflate (2 / 5) = 101 := by
  unfold bandInflate
  have h : (1 : ℝ) - 10000 * (2 / 5 - 2 / 5) ^ 2 = 1 := by norm_num
  rw [h, Real.smoothTransition.one_of_one_le le_rfl]
  norm_num

lemma bandInflate_eq_one_of_le {r : ℝ} (hr : r ≤ 39 / 100) : bandInflate r = 1 := by
  unfold bandInflate
  have hle : 1 - 10000 * (r - 2 / 5) ^ 2 ≤ 0 := by nlinarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]

lemma bandInflate_eq_one_of_ge {r : ℝ} (hr : 41 / 100 ≤ r) : bandInflate r = 1 := by
  unfold bandInflate
  have hle : 1 - 10000 * (r - 2 / 5) ^ 2 ≤ 0 := by nlinarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]

lemma contDiff_bandInflate_norm : ContDiff ℝ ∞ (fun u : Euc 2 => bandInflate ‖u‖) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ < 39 / 100
  · have hopen : IsOpen (Metric.ball (0 : Euc 2) (39 / 100)) := Metric.isOpen_ball
    have hmem : u ∈ Metric.ball (0 : Euc 2) (39 / 100) := by
      rwa [Metric.mem_ball, dist_zero_right]
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun w hw => ?_)
    exact bandInflate_eq_one_of_le
      (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < 39 / 100).le
  · push Not at hu
    have hne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc 2 => ‖w‖) u := contDiffAt_norm ℝ hne
    have hinner : ContDiffAt ℝ ∞ (fun w : Euc 2 => 1 - 10000 * (‖w‖ - 2 / 5) ^ 2) u :=
      contDiffAt_const.sub (contDiffAt_const.mul ((hnorm.sub contDiffAt_const).pow 2))
    exact contDiffAt_const.add
      (contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp u hinner))

end BandInflation

/-! ## Section 5: Exact `PreparedFramedPipeReplacement` Constructor -/

section ExactPipeReplacement

private lemma contDiffOn_modelFramedTube4D_swarm (η : ℝ) :
    ContDiffOn ℝ ∞ (modelFramedTube4D η)
      {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1} := by
  let Ω : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1}
  have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hnorm_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) Ω := fun z hz =>
    ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith [hz.1]))).comp z hp1.contDiffAt).contDiffWithinAt
  have hr_pos : ∀ z ∈ Ω, (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ := fun z hz => by linarith [hz.1]
  have hs_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => tubeProfileS ‖(euc4ToEuc2Prod z).1‖) Ω :=
    contDiff_tubeProfileS.comp_contDiffOn hnorm_cd
  have hρ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => tubeProfileR ‖(euc4ToEuc2Prod z).1‖) Ω :=
    contDiffOn_tubeProfileR.comp hnorm_cd hr_pos
  have hds_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖) Ω := by
    have h1 : ContDiff ℝ ∞ (deriv tubeProfileS) := by
      rw [contDiff_infty]; intro n
      exact (contDiff_succ_iff_deriv.mp (contDiff_infty.mp contDiff_tubeProfileS (n + 1))).2.2
    exact h1.comp_contDiffOn hnorm_cd
  have hdρ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖) Ω := by
    have h1 : ContDiffOn ℝ ∞ (deriv tubeProfileR) (Set.Ioi (0 : ℝ)) := by
      rw [contDiffOn_infty]; intro n
      have hsucc : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) tubeProfileR (Set.Ioi (0 : ℝ)) :=
        contDiffOn_infty.mp contDiffOn_tubeProfileR (n + 1)
      exact hsucc.deriv_of_isOpen isOpen_Ioi (by simp)
    exact h1.comp hnorm_cd hr_pos
  have hspd_sq_pos : ∀ z ∈ Ω,
      0 < deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ ^ 2 +
        deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ ^ 2 := fun z hz =>
    tubeProfile_embedded_immersion.2 _ ⟨hz.1.le, hz.2.le⟩
  have hspd_cd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      Real.sqrt (deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ ^ 2 +
        deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ ^ 2)) Ω :=
    ((hds_cd.pow 2).add (hdρ_cd.pow 2)).sqrt fun z hz => (hspd_sq_pos z hz).ne'
  have hspd_ne : ∀ z ∈ Ω,
      Real.sqrt (deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ ^ 2 +
        deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ ^ 2) ≠ 0 :=
    fun z hz => (Real.sqrt_pos.mpr (hspd_sq_pos z hz)).ne'
  have hns_cd := hdρ_cd.div hspd_cd hspd_ne
  have hnr_cd := hds_cd.neg.div hspd_cd hspd_ne
  have hrad_cd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      tubeProfileR ‖(euc4ToEuc2Prod z).1‖ + η * (euc4ToEuc2Prod z).2 0 *
        (-deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ /
          Real.sqrt (deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ ^ 2 +
            deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ ^ 2))) Ω :=
    hρ_cd.add (((contDiffOn_const (c := η)).mul hw0.contDiffOn).mul hnr_cd)
  have hfst : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![tubeProfileS ‖(euc4ToEuc2Prod z).1‖ + η * (euc4ToEuc2Prod z).2 0 *
          (deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ /
            Real.sqrt (deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ ^ 2 +
              deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ ^ 2)),
        η * (euc4ToEuc2Prod z).2 1] : Euc 2)) Ω := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    · exact hs_cd.add ((contDiffOn_const.mul hw0.contDiffOn).mul hns_cd)
    · exact contDiffOn_const.mul hw1.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      ((tubeProfileR ‖(euc4ToEuc2Prod z).1‖ + η * (euc4ToEuc2Prod z).2 0 *
          (-deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ /
            Real.sqrt (deriv tubeProfileS ‖(euc4ToEuc2Prod z).1‖ ^ 2 +
              deriv tubeProfileR ‖(euc4ToEuc2Prod z).1‖ ^ 2))) /
        ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1) Ω :=
    (hrad_cd.div hnorm_cd fun z hz => (hr_pos z hz).ne').smul hp1.contDiffOn
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hfst.prodMk hsnd)

private lemma modelFramedTube4D_mem_closedBall_two_swarm {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    {u w : Euc 2} (hu1 : 1 / 2 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 1) (hw2 : ‖w‖ ^ 2 ≤ 2) :
    modelFramedTube4D η (euc2ProdToEuc4 (u, w)) ∈ Metric.closedBall (0 : Euc4) 2 := by
  have hu_pos : 0 < ‖u‖ := by linarith
  have hw0 : |w 0| ≤ 3 / 2 := by
    have hsq : w 0 ^ 2 ≤ 2 := by
      have := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at this; simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [sq_nonneg (w 1)]
    have h1 : |w 0| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (w 0)]
  have hw1 : |w 1| ≤ 3 / 2 := by
    have hsq : w 1 ^ 2 ≤ 2 := by
      have := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two] at this; simp only [Real.norm_eq_abs, sq_abs] at this
      nlinarith [sq_nonneg (w 0)]
    have h1 : |w 1| ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (w 1)]
  have hρ_le := tubeProfileR_le_one hu1 hu2
  have hρ_ge := tubeProfileR_ge_half hu1 hu2
  have hs_01 : 0 ≤ tubeProfileS ‖u‖ ∧ tubeProfileS ‖u‖ ≤ 1 := by
    unfold tubeProfileS
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      by linarith [Real.smoothTransition.nonneg ((8 / 3 : ℝ) * (‖u‖ - 9 / 16))]⟩
  set ds := deriv tubeProfileS ‖u‖
  set dρ := deriv tubeProfileR ‖u‖
  set spd := Real.sqrt (ds ^ 2 + dρ ^ 2)
  have hspd_sq : 0 < ds ^ 2 + dρ ^ 2 := tubeProfile_embedded_immersion.2 ‖u‖ ⟨hu1, hu2⟩
  have hspd_pos : 0 < spd := Real.sqrt_pos.mpr hspd_sq
  set ns := dρ / spd
  set nr := -ds / spd
  have hns_le : |ns| ≤ 1 := by
    rw [abs_div, abs_of_pos hspd_pos, div_le_one hspd_pos]
    have hsq : |dρ| ^ 2 ≤ spd ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hspd_sq.le]; linarith [sq_nonneg ds]
    nlinarith [abs_nonneg dρ]
  have hnr_le : |nr| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hspd_pos, div_le_one hspd_pos]
    have hsq : |ds| ^ 2 ≤ spd ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hspd_sq.le]; linarith [sq_nonneg dρ]
    nlinarith [abs_nonneg ds]
  have hrad_abs : |tubeProfileR ‖u‖ + η * w 0 * nr| ≤ 11 / 8 := by
    have hterm : |η * w 0 * nr| ≤ 3 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hη_pos]
      have h1 : |w 0| * |nr| ≤ 3 / 2 := by nlinarith [abs_nonneg (w 0), abs_nonneg nr]
      nlinarith [abs_nonneg (w 0), abs_nonneg nr]
    have h2 : |tubeProfileR ‖u‖| = tubeProfileR ‖u‖ := abs_of_nonneg (by linarith)
    linarith [abs_add_le (tubeProfileR ‖u‖) (η * w 0 * nr)]
  have hs_abs : |tubeProfileS ‖u‖ + η * w 0 * ns| ≤ 11 / 8 := by
    have hterm : |η * w 0 * ns| ≤ 3 / 8 := by
      rw [abs_mul, abs_mul, abs_of_pos hη_pos]
      have h1 : |w 0| * |ns| ≤ 3 / 2 := by nlinarith [abs_nonneg (w 0), abs_nonneg ns]
      nlinarith [abs_nonneg (w 0), abs_nonneg ns]
    have h2 : |tubeProfileS ‖u‖| = tubeProfileS ‖u‖ := abs_of_nonneg hs_01.1
    linarith [abs_add_le (tubeProfileS ‖u‖) (η * w 0 * ns)]
  have ht_abs : |η * w 1| ≤ 3 / 8 := by
    rw [abs_mul, abs_of_pos hη_pos]; nlinarith [abs_nonneg (w 1)]
  rw [mem_closedBall_zero_iff]
  let y : Euc4 := modelFramedTube4D η (euc2ProdToEuc4 (u, w))
  have hy_fst : (euc4ToEuc2Prod y).1 = WithLp.toLp 2 ![tubeProfileS ‖u‖ + η * w 0 * ns, η * w 1] := by
    simp [y, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, ds, dρ, spd, ns]
  have hy_snd : (euc4ToEuc2Prod y).2 = ((tubeProfileR ‖u‖ + η * w 0 * nr) / ‖u‖) • u := by
    simp [y, modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4, ds, dρ, spd, nr]
  have hnorm_fst : ‖(euc4ToEuc2Prod y).1‖ ^ 2 = (tubeProfileS ‖u‖ + η * w 0 * ns) ^ 2 + (η * w 1) ^ 2 := by
    rw [hy_fst, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_snd : ‖(euc4ToEuc2Prod y).2‖ ^ 2 = (tubeProfileR ‖u‖ + η * w 0 * nr) ^ 2 := by
    rw [hy_snd, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu_pos,
      div_mul_cancel₀ _ hu_pos.ne', sq_abs]
  have hnorm_sq : ‖y‖ ^ 2 =
      (tubeProfileS ‖u‖ + η * w 0 * ns) ^ 2 + (η * w 1) ^ 2 + (tubeProfileR ‖u‖ + η * w 0 * nr) ^ 2 := by
    have he : ‖y‖ ^ 2 = ‖(euc4ToEuc2Prod y).1‖ ^ 2 + ‖(euc4ToEuc2Prod y).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    rw [he, hnorm_fst, hnorm_snd]
  have hs2 : (tubeProfileS ‖u‖ + η * w 0 * ns) ^ 2 ≤ (11 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (tubeProfileS ‖u‖ + η * w 0 * ns)]
  have ht2 : (η * w 1) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (η * w 1)]
  have hr2 : (tubeProfileR ‖u‖ + η * w 0 * nr) ^ 2 ≤ (11 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (tubeProfileR ‖u‖ + η * w 0 * nr)]
  have hy2 : ‖y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg y) (by norm_num)).mp hy2

private lemma modelFramedTube4D_core_avoids_PlaneA_swarm (η : ℝ) {u : Euc 2}
    (hu1 : 1 / 2 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 1) :
    modelFramedTube4D η (euc2ProdToEuc4 (u, 0)) ∉ DiffTop.PlaneA := by
  intro hA
  have h2 : modelFramedTube4D η (euc2ProdToEuc4 (u, 0)) 2 = 0 := hA.1
  have h3 : modelFramedTube4D η (euc2ProdToEuc4 (u, 0)) 3 = 0 := hA.2
  have hsnd0 : (euc4ToEuc2Prod (modelFramedTube4D η (euc2ProdToEuc4 (u, 0)))).2 = 0 := by
    ext i; fin_cases i
    · simpa [euc4ToEuc2Prod, mkEuc2] using h2
    · simpa [euc4ToEuc2Prod, mkEuc2] using h3
  have hsnd : (euc4ToEuc2Prod (modelFramedTube4D η (euc2ProdToEuc4 (u, 0)))).2 =
      (tubeProfileR ‖u‖ / ‖u‖) • u := by
    simp [modelFramedTube4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hn := congrArg norm (hsnd.symm.trans hsnd0)
  have hu_pos : 0 < ‖u‖ := by linarith
  have hR_ge := tubeProfileR_ge_half hu1 hu2
  rw [norm_smul, norm_zero, Real.norm_eq_abs, abs_div, abs_of_pos hu_pos,
    div_mul_cancel₀ _ hu_pos.ne', abs_of_nonneg (by linarith)] at hn
  linarith

/-- Given `D : CInfFramedDisc b`, `g : CInfFramedSphere M K`, and `T : SmoothPipeTubingData D g`
with locally injective middle tube, constructs `D' : CInfFramedDisc b` satisfying the **exact**
three-region `PreparedFramedPipeReplacement D D' g` together with full framing containment
`Set.range D'.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing`. -/
theorem exists_preparedFramedPipeReplacement_of_smoothPipeTubingData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (g : CInfFramedSphere M K)
    (T : SmoothPipeTubingData D g)
    (hTube_loc_inj : ∀ z ∈ {z : Euc4 | 1 / 2 * T.ρ₀ < ‖(euc4ToEuc2Prod z).1 - T.x₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - T.x₀‖ < T.ρ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1},
      ∃ U ∈ 𝓝 z, Set.InjOn (fun q : Euc4 =>
        modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - T.x₀),
          (euc4ToEuc2Prod q).2))) U) :
    ∃ D' : CInfFramedDisc b,
      PreparedFramedPipeReplacement D D' g ∧
      (∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ → D'.framing p = D.framing p) ∧
      (∀ x : ClosedD2, 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - T.x₀‖ → ‖(x : Euc 2) - T.x₀‖ ≤ T.ρ₀ →
        D'.core x ∉ T.pipeChart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 2)) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing := by
  classical
  have hρ_pos : 0 < T.ρ₀ := T.ρ₀_pos
  have hη_pos : 0 < T.η := T.η_pos
  have norm_smul_inv_pos : ∀ {ρ : ℝ}, 0 < ρ → ∀ v : Euc 2, ‖ρ⁻¹ • v‖ = ‖v‖ / ρ := fun hρ v => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  let wSq : Euc 2 → Euc 2 := fun w =>
    let t := ‖w‖ ^ 2
    let φ := Real.smoothTransition (t - 1)
    (1 / Real.sqrt (1 + φ * (t - 1))) • w
  have hwSq_eq : ∀ w : Euc 2, ‖w‖ ≤ 1 → wSq w = w := fun w hw => by
    dsimp only [wSq]
    have ht1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero,
      Real.sqrt_one, div_one, one_smul]
  have hwSq_den_ge1 : ∀ w : Euc 2, 1 ≤ 1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) := fun w => by
    by_cases h : ‖w‖ ^ 2 ≤ 1
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    · push Not at h
      have := Real.smoothTransition.nonneg (‖w‖ ^ 2 - 1)
      nlinarith
  have hwSq_norm_sq : ∀ w : Euc 2, ‖wSq w‖ ^ 2 ≤ 2 := fun w => by
    dsimp only [wSq]
    have hden_ge := hwSq_den_ge1 w
    have hsq_pos : 0 < Real.sqrt (1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) :=
      Real.sqrt_pos.mpr (by linarith)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hsq_pos), mul_pow,
      one_div, inv_pow, Real.sq_sqrt (by linarith), inv_mul_le_iff₀ (by linarith)]
    by_cases h : ‖w‖ ^ 2 ≤ 2
    · nlinarith
    · push Not at h
      have hφ1 : Real.smoothTransition (‖w‖ ^ 2 - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [hφ1]; linarith
  have hwSq_cd : ContDiff ℝ ∞ wSq := by
    have ht : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
      have heq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := by
        funext w; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    have hφ : ContDiff ℝ ∞ (fun w : Euc 2 => Real.smoothTransition (‖w‖ ^ 2 - 1)) :=
      Real.smoothTransition.contDiff.comp (ht.sub contDiff_const)
    have hrad : ContDiff ℝ ∞ (fun w : Euc 2 => 1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1)) :=
      contDiff_const.add (hφ.mul (ht.sub contDiff_const))
    have hpos : ∀ w : Euc 2, 1 + Real.smoothTransition (‖w‖ ^ 2 - 1) * (‖w‖ ^ 2 - 1) ≠ 0 :=
      fun w => by linarith [hwSq_den_ge1 w]
    exact (contDiff_const.div (hrad.sqrt hpos) fun w =>
      (Real.sqrt_pos.mpr (by linarith [hwSq_den_ge1 w])).ne').smul contDiff_id
  let dualMapSq : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (p.1 - T.x₀)))),
      WithLp.toLp 2 ![-(wSq p.2) 0, (wSq p.2) 1])
  let tubeMapSq : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    T.pipeChart.scaledEmbed (modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • (p.1 - T.x₀), wSq p.2)))
  let discMapSq : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    D.extMap (euc2ProdToEuc4 (p.1, wSq p.2))
  let extFinal : Euc4 → M := fun z =>
    let r := ‖(euc4ToEuc2Prod z).1 - T.x₀‖
    if r ≤ 1 / 2 * T.ρ₀ then dualMapSq z
    else if r < T.ρ₀ then tubeMapSq z
    else discMapSq z
  have htubeSq_ball2 : ∀ z : Euc4,
      1 / 2 * T.ρ₀ ≤ ‖(euc4ToEuc2Prod z).1 - T.x₀‖ →
      ‖(euc4ToEuc2Prod z).1 - T.x₀‖ ≤ T.ρ₀ →
      modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀),
        wSq (euc4ToEuc2Prod z).2)) ∈ Metric.closedBall (0 : Euc4) 2 := by
    intro z h1 h2
    refine modelFramedTube4D_mem_closedBall_two_swarm hη_pos T.η_small ?_ ?_ (hwSq_norm_sq _)
    · rw [norm_smul_inv_pos hρ_pos, le_div_iff₀ hρ_pos]; linarith
    · rw [norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; exact h2
  have hagreeSq_outer : ∀ z : Euc4, 15 / 16 * T.ρ₀ < ‖(euc4ToEuc2Prod z).1 - T.x₀‖ →
      ‖(euc4ToEuc2Prod z).1 - T.x₀‖ ≤ T.ρ₀ → tubeMapSq z = discMapSq z := by
    intro z h1 h2
    let p := euc4ToEuc2Prod z
    have hp1 : 15 / 16 < ‖T.ρ₀⁻¹ • (p.1 - T.x₀)‖ := by
      rw [norm_smul_inv_pos hρ_pos, lt_div_iff₀ hρ_pos]; linarith
    have hp2 : ‖T.ρ₀⁻¹ • (p.1 - T.x₀)‖ ≤ 1 := by
      rw [norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; exact h2
    dsimp only [tubeMapSq, discMapSq]
    rw [modelFramedTube4D_on_outer_collar T.η hp1 hp2, T.match_disc p.1 (wSq p.2) h1 h2]
  have hagreeSq_inner : ∀ z : Euc4, 1 / 2 * T.ρ₀ ≤ ‖(euc4ToEuc2Prod z).1 - T.x₀‖ →
      ‖(euc4ToEuc2Prod z).1 - T.x₀‖ < 9 / 16 * T.ρ₀ → tubeMapSq z = dualMapSq z := by
    intro z h1 h2
    let p := euc4ToEuc2Prod z
    have hp1 : 1 / 2 ≤ ‖T.ρ₀⁻¹ • (p.1 - T.x₀)‖ := by
      rw [norm_smul_inv_pos hρ_pos, le_div_iff₀ hρ_pos]; linarith
    have hp2 : ‖T.ρ₀⁻¹ • (p.1 - T.x₀)‖ < 9 / 16 := by
      rw [norm_smul_inv_pos hρ_pos, div_lt_iff₀ hρ_pos]; linarith
    dsimp only [tubeMapSq, dualMapSq]
    rw [modelFramedTube4D_on_inner_collar T.η hp1 hp2, T.match_dual p.1 (wSq p.2) h1 h2]
  have hp1_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    contDiff_fst.comp contDiff_euc4ToEuc2Prod
  have hp2_cd : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
    contDiff_snd.comp contDiff_euc4ToEuc2Prod
  have hdual_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ dualMapSq := by
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 =>
        sphereReflectTo T.u₀ (sphereS2HemisphereMinus
          ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((euc4ToEuc2Prod z).1 - T.x₀))))) :=
      (contDiff_sphereReflectTo T.u₀).comp
        (contDiff_sphereS2HemisphereMinus.comp
          (((hp1_cd.sub contDiff_const).const_smul T.ρ₀⁻¹).const_smul (2 * T.latR)⁻¹))
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 =>
        (WithLp.toLp 2 ![-(wSq (euc4ToEuc2Prod z).2) 0, (wSq (euc4ToEuc2Prod z).2) 1] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hwSq_cd.comp hp2_cd)).neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hwSq_cd.comp hp2_cd)
    exact g.contMDiff_extMap.comp (h1.prodMk h2).contMDiff
  have hdisc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ discMapSq :=
    D.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (hp1_cd.prodMk (hwSq_cd.comp hp2_cd))).contMDiff
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extFinal := by
    intro z
    by_cases h1 : ‖(euc4ToEuc2Prod z).1 - T.x₀‖ < 9 / 16 * T.ρ₀
    · have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - T.x₀‖ < 9 / 16 * T.ρ₀} :=
        isOpen_lt (hp1_cd.continuous.sub continuous_const).norm continuous_const
      refine hdual_sm.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds h1) fun q hq => ?_)
      rw [mem_ofPred_eq] at hq
      dsimp only [extFinal]
      by_cases hle : ‖(euc4ToEuc2Prod q).1 - T.x₀‖ ≤ 1 / 2 * T.ρ₀
      · rw [ite_eq_left hle]
      · push Not at hle
        rw [ite_eq_right (not_le.mpr hle), ite_eq_left (by linarith)]
        exact hagreeSq_inner q hle.le hq
    · push Not at h1
      by_cases h2 : 15 / 16 * T.ρ₀ < ‖(euc4ToEuc2Prod z).1 - T.x₀‖
      · have hopen : IsOpen {q : Euc4 | 15 / 16 * T.ρ₀ < ‖(euc4ToEuc2Prod q).1 - T.x₀‖} :=
          isOpen_lt continuous_const (hp1_cd.continuous.sub continuous_const).norm
        refine hdisc_sm.contMDiffAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds h2) fun q hq => ?_)
        rw [mem_ofPred_eq] at hq
        dsimp only [extFinal]
        rw [ite_eq_right (by linarith : ¬ ‖(euc4ToEuc2Prod q).1 - T.x₀‖ ≤ 1 / 2 * T.ρ₀)]
        by_cases hlt : ‖(euc4ToEuc2Prod q).1 - T.x₀‖ < T.ρ₀
        · rw [ite_eq_left hlt]; exact hagreeSq_outer q hq hlt.le
        · rw [ite_eq_right hlt]
      · push Not at h2
        let U_mid : Set Euc4 := {q : Euc4 | 1 / 2 * T.ρ₀ < ‖(euc4ToEuc2Prod q).1 - T.x₀‖ ∧
          ‖(euc4ToEuc2Prod q).1 - T.x₀‖ < T.ρ₀}
        have hU_open : IsOpen U_mid :=
          (isOpen_lt continuous_const (hp1_cd.continuous.sub continuous_const).norm).inter
            (isOpen_lt (hp1_cd.continuous.sub continuous_const).norm continuous_const)
        have hzU : z ∈ U_mid := ⟨by linarith, by linarith⟩
        have htube_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ tubeMapSq z := by
          let prep : Euc4 → Euc4 := fun q =>
            euc2ProdToEuc4 (T.ρ₀⁻¹ • ((euc4ToEuc2Prod q).1 - T.x₀), wSq (euc4ToEuc2Prod q).2)
          have hprep_cd : ContDiff ℝ ∞ prep :=
            contDiff_euc2ProdToEuc4.comp (((hp1_cd.sub contDiff_const).const_smul T.ρ₀⁻¹).prodMk (hwSq_cd.comp hp2_cd))
          have hprep_in : ∀ q ∈ U_mid,
              1 / 2 < ‖(euc4ToEuc2Prod (prep q)).1‖ ∧ ‖(euc4ToEuc2Prod (prep q)).1‖ < 1 := fun q hq => by
            simp only [prep, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul_inv_pos hρ_pos]
            exact ⟨(lt_div_iff₀ hρ_pos).mpr (by linarith [hq.1]), (div_lt_one hρ_pos).mpr hq.2⟩
          have hm_at : ContDiffAt ℝ ∞ (modelFramedTube4D T.η ∘ prep) z :=
            ((contDiffOn_modelFramedTube4D_swarm T.η).comp hprep_cd.contDiffOn hprep_in).contDiffAt
              (hU_open.mem_nhds hzU)
          have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.pipeChart.scaledEmbed
              ((modelFramedTube4D T.η ∘ prep) z) := by
            have hball := htubeSq_ball2 z hzU.1.le hzU.2.le
            have hinB : (modelFramedTube4D T.η ∘ prep) z ∈
                Metric.ball (0 : Euc4) (T.pipeChart.radius / T.pipeChart.scale) := by
              rw [mem_ball_zero_iff, lt_div_iff₀ T.pipeChart.scale_pos]
              have hle2 : ‖(modelFramedTube4D T.η ∘ prep) z‖ ≤ 2 := mem_closedBall_zero_iff.mp hball
              nlinarith [T.pipe_scale, T.pipeChart.scale_pos]
            have hsm_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T.pipeChart.scaledEmbed
                (Metric.ball (0 : Euc4) (T.pipeChart.radius / T.pipeChart.scale)) := by
              have hsymm := contMDiffOn_symm_of_mem_maximalAtlas T.pipeChart.e_mem_atlas
              have haff : ContDiff ℝ ∞ T.pipeChart.scaledAffine :=
                contDiff_const.add (contDiff_id.const_smul T.pipeChart.scale)
              exact hsymm.comp haff.contMDiff.contMDiffOn fun w hw =>
                T.pipeChart.closedBall_subset_target (Metric.ball_subset_closedBall
                  (T.pipeChart.scaledAffine_mem_ball_of_mem_ball hw))
            exact hsm_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hinB)
          change ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (T.pipeChart.scaledEmbed ∘ (modelFramedTube4D T.η ∘ prep)) z
          exact hch_at.comp z hm_at.contMDiffAt
        refine htube_at.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU_open.mem_nhds hzU) fun q hq => ?_)
        dsimp only [extFinal]
        rw [ite_eq_right (not_le.mpr hq.1), ite_eq_left hq.2]
  have hhandle_eq : ∀ p : StandardHandle,
      (T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ → extFinal (handleToEuc4 p) = D.framing p) ∧
      (1 / 2 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖ → ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀ →
        extFinal (handleToEuc4 p) = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2))))) ∧
      (‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
        extFinal (handleToEuc4 p) = g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
          ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) := fun p => by
    have hw1 : wSq (p.2 : Euc 2) = (p.2 : Euc 2) := hwSq_eq _ (norm_le_one_of_closedD2 p.2)
    refine ⟨fun hge => ?_, fun hlo hhi => ?_, fun hle => ?_⟩
    · dsimp only [extFinal, discMapSq, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hge), hw1]
      exact D.extMap_eq p
    · dsimp only [extFinal, tubeMapSq, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi, hw1]
    · dsimp only [extFinal, dualMapSq, handleToEuc4]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left hle, hw1]
  have hrange_sub : ∀ p : StandardHandle,
      extFinal (handleToEuc4 p) ∈ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing := fun p => by
    by_cases hle : ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀
    · rw [(hhandle_eq p).2.2 hle]
      right
      let u : SphereS2 := ⟨sphereReflectTo T.u₀ (sphereS2HemisphereMinus
          ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
        sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
      let v : ClosedD2 := ⟨WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1] : Euc 2)‖ ^ 2 = ‖(p.2 : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have h1' := norm_le_one_of_closedD2 p.2
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1] : Euc 2),
          norm_nonneg (p.2 : Euc 2)]⟩
      exact ⟨(u, v), (g.extMap_eq u v).symm⟩
    · push Not at hle
      by_cases hlt : ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀
      · rw [(hhandle_eq p).2.1 hle hlt]
        left; right
        have h2b : modelFramedTube4D T.η
            (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2))) ∈
            Metric.closedBall (0 : Euc4) 2 := by
          have hw1 : wSq (p.2 : Euc 2) = (p.2 : Euc 2) := hwSq_eq _ (norm_le_one_of_closedD2 p.2)
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] using
            htubeSq_ball2 (handleToEuc4 p)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle.le)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hlt.le)
        exact T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le ⟨_, h2b, rfl⟩
      · push Not at hlt
        rw [(hhandle_eq p).1 hlt]
        left; left; exact ⟨p, rfl⟩
  let D' : CInfFramedDisc b := {
    framing := ⟨fun p => extFinal (handleToEuc4 p),
      hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have hge : T.ρ₀ ≤ ‖(p.1.1 : Euc 2) - T.x₀‖ := by
        by_contra hlt; push Not at hlt
        have hopen : (p.1.1 : Euc 2) ∈ OpenD2 :=
          T.ball_in_open (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le)
        have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hlt1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hopen
        linarith
      exact ((hhandle_eq p.1).1 hge).trans (D.agrees_boundary p)
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hK
      rcases hrange_sub p with (hD | hC) | hg
      · exact Set.disjoint_left.mp D.disjoint_K hD hK
      · exact Set.disjoint_left.mp T.pipeChart.disjoint_K hC hK
      · exact Set.disjoint_left.mp g.disjoint_K hg hK
    locally_injective := fun p => by
      by_cases h1 : ‖(p.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀
      · have hopen1 : IsOpen {q : StandardHandle | ‖(q.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀} :=
          isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
        let u0 : ClosedD2 := ⟨T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), by
          rw [mem_closedBall_zero_iff, norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; linarith⟩
        obtain ⟨U0, hU0_nhds, hU0_inj⟩ := T.dual_loc_inj u0 p.2
        obtain ⟨ε0, hε0_pos, hε0_sub⟩ := Metric.mem_nhds_iff.mp hU0_nhds
        let V : Set StandardHandle := {q : StandardHandle |
          ‖(q.1 : Euc 2) - T.x₀‖ < 9 / 16 * T.ρ₀ ∧
          dist (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀)) (u0 : Euc 2) < ε0 ∧
          dist (q.2 : Euc 2) (p.2 : Euc 2) < ε0}
        have hV_open : IsOpen V :=
          hopen1.inter ((isOpen_lt (((continuous_subtype_val.comp continuous_fst).sub continuous_const).const_smul
            T.ρ₀⁻¹ |>.dist continuous_const) continuous_const).inter
            (isOpen_lt ((continuous_subtype_val.comp continuous_snd).dist continuous_const) continuous_const))
        have hpV : p ∈ V := ⟨h1, by simp [u0, dist_self, hε0_pos], by simp [dist_self, hε0_pos]⟩
        refine ⟨V, hV_open.mem_nhds hpV, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
        have hval : ∀ q ∈ V, extFinal (handleToEuc4 q) = dualMapSq (handleToEuc4 q) := fun q hq => by
          dsimp only [extFinal]
          by_cases hle : ‖(euc4ToEuc2Prod (handleToEuc4 q)).1 - T.x₀‖ ≤ 1 / 2 * T.ρ₀
          · rw [ite_eq_left hle]
          · push Not at hle
            have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 q)).1 - T.x₀‖ < 9 / 16 * T.ρ₀ := by
              simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq.1
            rw [ite_eq_right (not_le.mpr hle), ite_eq_left (by linarith)]
            exact hagreeSq_inner (handleToEuc4 q) hle.le hlt
        change extFinal (handleToEuc4 q₁) = extFinal (handleToEuc4 q₂) at hEq
        rw [hval q₁ hq₁, hval q₂ hq₂] at hEq
        let a₁ : ClosedD2 × ClosedD2 := (⟨T.ρ₀⁻¹ • ((q₁.1 : Euc 2) - T.x₀), by
          rw [mem_closedBall_zero_iff, norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; linarith [hq₁.1]⟩, q₁.2)
        let a₂ : ClosedD2 × ClosedD2 := (⟨T.ρ₀⁻¹ • ((q₂.1 : Euc 2) - T.x₀), by
          rw [mem_closedBall_zero_iff, norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; linarith [hq₂.1]⟩, q₂.2)
        have ha₁ : a₁ ∈ U0 := hε0_sub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq₁.2.1 hq₁.2.2)
        have ha₂ : a₂ ∈ U0 := hε0_sub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq₂.2.1 hq₂.2.2)
        have ha_eq : a₁ = a₂ := hU0_inj ha₁ ha₂ (by
          simpa only [dualMapSq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
            hwSq_eq q₁.2.1 (norm_le_one_of_closedD2 q₁.2),
            hwSq_eq q₂.2.1 (norm_le_one_of_closedD2 q₂.2)] using hEq)
        have h1' : T.ρ₀⁻¹ • ((q₁.1 : Euc 2) - T.x₀) = T.ρ₀⁻¹ • ((q₂.1 : Euc 2) - T.x₀) :=
          congrArg (fun x : ClosedD2 × ClosedD2 => (x.1 : Euc 2)) ha_eq
        have h2' : a₁.2 = a₂.2 := congrArg Prod.snd ha_eq
        exact Prod.ext
          (Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hρ_pos.ne') h1')))
          h2'
      · push Not at h1
        by_cases h2 : 15 / 16 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖
        · obtain ⟨U_D, hUD_nhds, hUD_inj⟩ := D.locally_injective p
          let V₁ : Set StandardHandle := {q | 15 / 16 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖}
          have hV₁_open : IsOpen V₁ :=
            isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
          refine ⟨V₁ ∩ U_D, Filter.inter_mem (hV₁_open.mem_nhds h2) hUD_nhds, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
          have hqD : ∀ q ∈ V₁, extFinal (handleToEuc4 q) = D.framing q := fun q hq => by
            have hq' : 15 / 16 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖ := hq
            by_cases hge : T.ρ₀ ≤ ‖(q.1 : Euc 2) - T.x₀‖
            · exact (hhandle_eq q).1 hge
            · push Not at hge
              have hlo : 1 / 2 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖ := by linarith
              rw [(hhandle_eq q).2.1 hlo hge]
              have hw1 : wSq (q.2 : Euc 2) = (q.2 : Euc 2) := hwSq_eq _ (norm_le_one_of_closedD2 q.2)
              have hagg := hagreeSq_outer (handleToEuc4 q)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq')
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hge.le)
              have hagg' : T.pipeChart.scaledEmbed (modelFramedTube4D T.η
                  (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2)))) =
                  D.extMap (handleToEuc4 q) := by
                simpa [tubeMapSq, discMapSq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] using hagg
              exact hagg'.trans (D.extMap_eq q)
          exact hUD_inj hq₁.2 hq₂.2 ((hqD q₁ hq₁.1).symm.trans (hEq.trans (hqD q₂ hq₂.1)))
        · push Not at h2
          have hp_mid : handleToEuc4 p ∈ {z : Euc4 | 1 / 2 * T.ρ₀ < ‖(euc4ToEuc2Prod z).1 - T.x₀‖ ∧
              ‖(euc4ToEuc2Prod z).1 - T.x₀‖ < T.ρ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
            simp only [Set.mem_ofPred_eq, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
            exact ⟨by linarith, by linarith, norm_le_one_of_closedD2 p.2⟩
          obtain ⟨U_t, hUt_nhds, hUt_inj⟩ := hTube_loc_inj (handleToEuc4 p) hp_mid
          let V_m : Set StandardHandle := {q | 1 / 2 * T.ρ₀ < ‖(q.1 : Euc 2) - T.x₀‖ ∧
            ‖(q.1 : Euc 2) - T.x₀‖ < T.ρ₀}
          have hVm_open : IsOpen V_m :=
            (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
              (isOpen_lt ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const)
          have hpVm : p ∈ V_m := ⟨by linarith, by linarith⟩
          refine ⟨V_m ∩ handleToEuc4 ⁻¹' U_t,
            Filter.inter_mem (hVm_open.mem_nhds hpVm)
              (isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hUt_nhds),
            fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
          have hqEq : ∀ q ∈ V_m, extFinal (handleToEuc4 q) =
              T.pipeChart.scaledEmbed (modelFramedTube4D T.η
                (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2)))) :=
            fun q hq => (hhandle_eq q).2.1 hq.1 hq.2
          have hEq' := (hqEq q₁ hq₁.1).symm.trans (hEq.trans (hqEq q₂ hq₂.1))
          have hIn2 : ∀ q ∈ V_m, modelFramedTube4D T.η
              (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((q.1 : Euc 2) - T.x₀), (q.2 : Euc 2))) ∈
              Metric.closedBall (0 : Euc4) 2 := fun q hq => by
            have hw1 : wSq (q.2 : Euc 2) = (q.2 : Euc 2) := hwSq_eq _ (norm_le_one_of_closedD2 q.2)
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hw1] using
              htubeSq_ball2 (handleToEuc4 q)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq.1.le)
                (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hq.2.le)
          have hChartInj : Set.InjOn T.pipeChart.scaledEmbed (Metric.closedBall (0 : Euc4) 2) :=
            T.pipeChart.scaledEmbed_injOn T.pipe_scale.le
          have hmEq := hChartInj (hIn2 q₁ hq₁.1) (hIn2 q₂ hq₂.1) hEq'
          have hEqH : handleToEuc4 q₁ = handleToEuc4 q₂ := hUt_inj hq₁.2 hq₂.2 (by
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hmEq)
          exact isEmbedding_handleToEuc4.injective hEqH
    extMap := extFinal
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl
  }
  refine ⟨D', ⟨T, fun p hge => (hhandle_eq p).1 hge, fun p hlo hhi => (hhandle_eq p).2.1 hlo hhi,
    fun p hle => (hhandle_eq p).2.2 hle⟩, fun p hge => (hhandle_eq p).1 hge, ?_, ?_⟩
  · intro x h1 h2 hmem
    obtain ⟨y, ⟨hyA, hy2⟩, hyEq⟩ := hmem
    have hcore_eq : D'.core x = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - T.x₀), 0))) := by
      let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hw0 : wSq (0 : Euc 2) = 0 := hwSq_eq 0 (by simp)
      by_cases hlo : ‖(x : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀
      · have heq_r : ‖(x : Euc 2) - T.x₀‖ = 1 / 2 * T.ρ₀ := le_antisymm hlo h1
        change extFinal (handleToEuc4 p) = _
        rw [(hhandle_eq p).2.2 hlo]
        have hagg := hagreeSq_inner (handleToEuc4 p)
          (by simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
          (by simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, heq_r] using
            show 1 / 2 * T.ρ₀ < 9 / 16 * T.ρ₀ by linarith)
        simpa [tubeMapSq, dualMapSq, p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hw0] using hagg.symm
      · push Not at hlo
        by_cases hhi : ‖(x : Euc 2) - T.x₀‖ < T.ρ₀
        · exact (hhandle_eq p).2.1 hlo hhi
        · push Not at hhi
          have heq_r : ‖(x : Euc 2) - T.x₀‖ = T.ρ₀ := le_antisymm h2 hhi
          change extFinal (handleToEuc4 p) = _
          rw [(hhandle_eq p).1 hhi]
          have hagg := hagreeSq_outer (handleToEuc4 p)
            (by simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, heq_r] using
              show 15 / 16 * T.ρ₀ < T.ρ₀ by linarith)
            (by simpa [p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
          have hagg' : T.pipeChart.scaledEmbed (modelFramedTube4D T.η
              (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - T.x₀), 0))) = D.extMap (handleToEuc4 p) := by
            simpa [tubeMapSq, discMapSq, p, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hw0] using hagg
          exact (D.extMap_eq p).symm.trans hagg'.symm
    have hIn2 : modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - T.x₀), 0)) ∈
        Metric.closedBall (0 : Euc4) 2 := by
      refine modelFramedTube4D_mem_closedBall_two_swarm hη_pos T.η_small ?_ ?_ (by simp)
      · rw [norm_smul_inv_pos hρ_pos, le_div_iff₀ hρ_pos]; linarith
      · rw [norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; exact h2
    have hEq_m : modelFramedTube4D T.η (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - T.x₀), 0)) = y :=
      T.pipeChart.scaledEmbed_injOn T.pipe_scale.le hIn2 hy2 (hcore_eq.symm.trans hyEq.symm)
    have hnotA := modelFramedTube4D_core_avoids_PlaneA_swarm T.η
      (u := T.ρ₀⁻¹ • ((x : Euc 2) - T.x₀))
      (by rw [norm_smul_inv_pos hρ_pos, le_div_iff₀ hρ_pos]; linarith)
      (by rw [norm_smul_inv_pos hρ_pos, div_le_one hρ_pos]; exact h2)
    exact hnotA (hEq_m.symm ▸ hyA)
  · rintro _ ⟨p, rfl⟩; exact hrange_sub p

end ExactPipeReplacement

#print axioms exists_retained_circle_point_of_bandStart_le_quarter
#print axioms not_p1aStage4TorusAttachments_piece_of_colliding_circle_fibers
#print axioms one_connected_compl_all_r200_of_tubes
#print axioms det_fderiv_swapShiftEuc4
#print axioms contDiff_bandInflate_norm
#print axioms exists_preparedFramedPipeReplacement_of_smoothPipeTubingData

end Poincare4DModern.Final
