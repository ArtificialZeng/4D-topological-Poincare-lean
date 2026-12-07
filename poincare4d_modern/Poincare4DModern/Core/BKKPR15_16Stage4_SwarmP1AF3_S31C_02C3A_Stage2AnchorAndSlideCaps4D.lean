import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02B_Stage2CorridorCommutator4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02C2_Stage1Clear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D

/-!
# `S31C_02C3A`: Live Stage-2 Anchor & Slide Corridor Square Caps (`b_B`-Free & Obstruction-14-Free)

Instantiates `S31C_02B.s31c_stage2_base_seam_corridor_cap_sq` unconditionally on every live Stage-2
body `G := (if isB then S2_r1.GB l j else S2_r1.GA l j).stage` and builds the universal square-collar
gluer plus Stage-2 base and Stage-2 torus slide-to-anchor corridor square caps:

1. **Section 1 (`s31c_stage1_str_negOrtho_cap_nobB`)**: Unconditional Obstruction-14-free, `b_B`-free
   Stage-1 torus meridian cap at `(s31cNegOrthoS1, torusBaseE0)` (`isB = false`) and
   `(torusBaseE0, s31cNegOrthoS1)` with negated fiber (`isB = true`), lifted to ANY `r_hi ∈ (1, 1 + ε_cap]`.
2. **Section 2 (`s31c_stage2_anchor_corridor_cap_sq`)**: Discharges `hCor_exists` via
   `V0_03A.v0_stage1_localFill_collar_clear_capBdy` (`.localFill`) and
   `R2B_05B2.r2b_stage2_parTorus_wide_corridor_of_extClear` (`.parallelTorus`), discharges `hDμ_exists`
   via Section 1, and encodes `U_shell`-containment by adding `U_shellᶜ` into `K_avoid`.
3. **Section 3 (`s31c_corridor_sq_collar_glue`, `s31c_stage2_base_slide_corridor_cap_sq`,
   `s31c_stage2_torus_slide_corridor_cap_sq`)**: Glues any `K_bB ∪ K_MB`-free outer collar homotopy onto
   `C_anc` (handling both `sgn = true` and `sgn = false` while preserving `hG_vert` verbatim!) and
   slides any interior Stage-2 base or Stage-2 torus meridian circle onto `C_anc`.
-/

noncomputable section

namespace Poincare4DModern.Core

open Set Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Dependent selector for the Stage-2 `SmoothModelSurfaceStage4D` (`GA` when `isB = false`, `GB` when `isB = true`). -/
abbrev s31cS2Stage
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
    (isB : Bool) → SmoothModelSurfaceStage4D
      (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j)
  | true => (S2_r1.GB l j).stage
  | false => (S2_r1.GA l j).stage

section Stage1NegOrthoCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `s31cNegOrthoS1` equals `r2bNegOrthoS1` (`(0, -1)`). -/
lemma s31cNegOrthoS1_eq_r2bNegOrthoS1 : s31cNegOrthoS1 = r2bNegOrthoS1 := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [s31cNegOrthoS1, r2bNegOrthoS1, r2bUnitCircle, rotAngle2D_torusBaseE0]

/-- Explicit `b_B`-free path from `(e₀, s31cNegOrthoS1)` to `torusPuncturedBdry` staying on `θ = e₀`. -/
def s31cNegOrthoPathB : C(unitInterval, BoundaryS1 × BoundaryS1) :=
  ⟨fun s => (r2bBaseE0S1, r2bUnitCircle (-(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle)),
   continuous_const.prodMk
     (r2bUnitCircle_continuous.comp
        (((continuous_const.sub continuous_subtype_val).neg.mul continuous_const).sub
          (continuous_subtype_val.mul continuous_const)))⟩

lemma s31cNegOrthoPathB_props :
    s31cNegOrthoPathB 0 = (r2bBaseE0S1, s31cNegOrthoS1) ∧
    s31cNegOrthoPathB 1 ∈ torusPuncturedBdry ∧
    (∀ s : unitInterval, s31cNegOrthoPathB s ∈ torusPunctured2D) ∧
    (∀ s : unitInterval, (s31cNegOrthoPathB s).1.1 = rotAngle2D 0 torusBaseE0) := by
  obtain ⟨ht0, ht1⟩ := r2bSeamAngle_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · rfl
    · apply Subtype.ext; ext i; fin_cases i <;>
        simp [s31cNegOrthoPathB, s31cNegOrthoS1, r2bUnitCircle, rotAngle2D_torusBaseE0]
  · change ‖torusBaseE0 - torusBaseE0‖ ^ 2 + ‖(s31cNegOrthoPathB 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    simpa [s31cNegOrthoPathB, r2bUnitCircle] using r2b_rotAngle2D_seamAngle_dist_sq.2
  · intro s
    let t : ℝ := -(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle
    have ht_lo : -(Real.pi / 2) ≤ t := by dsimp only [t]; nlinarith [s.2.1, s.2.2]
    have ht_hi : t ≤ -r2bSeamAngle := by dsimp only [t]; nlinarith [s.2.1, s.2.2]
    change (1 / 16 : ℝ) ≤ ‖torusBaseE0 - torusBaseE0‖ ^ 2 + ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, r2b_rotAngle2D_dist_sq_base]
    have hcm : Real.cos t ≤ Real.cos r2bSeamAngle := by
      rw [← Real.cos_neg t]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    have hcs := r2b_rotAngle2D_seamAngle_dist_sq.1
    rw [r2b_rotAngle2D_dist_sq_base] at hcs
    linarith
  · intro _; rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [s31cNegOrthoPathB, r2bBaseE0S1, torusBaseE0]

/-- Helper: `SmoothModelGrope4D b 1` has `bodyCarrier = stage.toThickened.thickening`. -/
lemma s31c_grope1_bodyCarrier_eq_thickening
    {K' : Set M} {b' : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b' 1) :
    G.bodyCarrier = G.stage.toThickened.thickening :=
  subset_antisymm
    (union_subset (union_subset Subset.rfl (iUnion_subset G.stage.toThickened.basisA_subset))
      (iUnion_subset G.stage.toThickened.basisB_subset))
    (subset_union_left.trans subset_union_left)

private lemma s31c_norm_torusThickMap_sub_v_c3 (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
  have hθ : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : Euc 2)
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 θ] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hφ : (φ.1 0) ^ 2 + (φ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (φ : Euc 2)
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 φ] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hsq : ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ^ 2 =
      (1 / 16 : ℝ) * ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp only [torusThickMap, PiLp.sub_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Real.norm_eq_abs, sq_abs]
    calc ((1 + 1 / 4 * v₁ 0) * θ.1 0 - (1 + 1 / 4 * v₂ 0) * θ.1 0) ^ 2 +
          ((1 + 1 / 4 * v₁ 0) * θ.1 1 - (1 + 1 / 4 * v₂ 0) * θ.1 1) ^ 2 +
          ((1 + 1 / 4 * v₁ 1) * φ.1 0 - (1 + 1 / 4 * v₂ 1) * φ.1 0) ^ 2 +
          ((1 + 1 / 4 * v₁ 1) * φ.1 1 - (1 + 1 / 4 * v₂ 1) * φ.1 1) ^ 2
        = (1 / 16 : ℝ) * ((v₁ 0 - v₂ 0) ^ 2 * ((θ.1 0) ^ 2 + (θ.1 1) ^ 2) +
            (v₁ 1 - v₂ 1) ^ 2 * ((φ.1 0) ^ 2 + (φ.1 1) ^ 2)) := by ring
      _ = (1 / 16 : ℝ) * ((v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2) := by rw [hθ, hφ]; ring
  nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂), norm_nonneg (v₁ - v₂)]

private lemma s31c_punctureCenter_sep {g : ℕ} (hg : 1 ≤ g) {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) :
    4 * punctureRadius g ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ := by
  have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : (punctureCenter g j₁) 0 - (punctureCenter g j₂) 0 =
      (2 * ((j₁.1 : ℝ) - (j₂.1 : ℝ))) / (8 * (g : ℝ)) := by
    simp only [punctureCenter, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring
  have hne' : (j₁.1 : ℤ) ≠ (j₂.1 : ℤ) := fun h => hne (Fin.ext (Int.ofNat.inj h))
  have habs : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
    have : (1 : ℤ) ≤ |(j₁.1 : ℤ) - (j₂.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne')
    exact_mod_cast this
  have hsep0 : 1 / (4 * (g : ℝ)) ≤ |(punctureCenter g j₁) 0 - (punctureCenter g j₂) 0| := by
    rw [h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (g : ℝ)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm : 2 / (8 * (g : ℝ)) = 1 / (4 * (g : ℝ)) := by field_simp [hg'.ne']; ring
    rw [← hm]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsep : 1 / (4 * (g : ℝ)) ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
    hsep0.trans (by simpa using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (punctureCenter g j₁ - punctureCenter g j₂) 0))
  have h4r : 4 * punctureRadius g = 1 / (4 * (g : ℝ)) := by unfold punctureRadius; field_simp [hg'.ne']; ring
  linarith

private lemma s31c_punctureSeam_mem_base {g : ℕ} (hg : 1 ≤ g) {j₂ : Fin g} {u : Euc 2}
    (hu : ‖u - punctureCenter g j₂‖ = punctureRadius g) :
    ∀ j₃ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₃‖ := fun j₃ => by
  by_cases hj : j₃ = j₂
  · subst hj; exact hu.ge
  · have hsep := s31c_punctureCenter_sep hg hj
    have htri := norm_sub_norm_le (punctureCenter g j₃ - punctureCenter g j₂) (u - punctureCenter g j₂)
    rw [show (punctureCenter g j₃ - punctureCenter g j₂) - (u - punctureCenter g j₂) =
          punctureCenter g j₃ - u by abel, norm_sub_rev (punctureCenter g j₃) u, hu] at htri
    linarith [punctureRadius_pos hg]

private lemma s31c_v6StepDKbB_isClosed_c3
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : IsClosed (v6StepDKbB Qv) := by
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hlf : LocallyFinite (fun k : Qv.Q.S.κ =>
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) :=
    Qv.Q.transverse_lf.subset fun k =>
      ((Qv.Q.transverseSurface k).body.basisB_subset _).trans (subset_union_left.trans subset_union_left)
  exact hlf.isClosed_iUnion fun k =>
    (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).isEmbedding.continuous).isClosed

/-- **Unconditional Obstruction-14-Free, `b_B`-Free Stage-1 Meridian Cap at `s31cNegOrthoS1`
(`s31c_stage1_str_negOrtho_cap_nobB`)**:
For both `isB = false` (`(s31cNegOrthoS1, torusBaseE0)`, fiber `r_hi • z`) and `isB = true`
(`(torusBaseE0, s31cNegOrthoS1)`, fiber `r_hi • (-z)`), produces `ε_cap ∈ (0, 1/8]` such that for
EVERY `r_hi ∈ (1, 1 + ε_cap]`, there is a continuous meridian cap `D_μ : C(ClosedD2, M)` avoiding
`K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening` inside `U_shell`! -/
theorem s31c_stage1_str_negOrtho_cap_nobB
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB : Bool)
    {K_extra U_shell : Set M}
    (hK_cl : IsClosed K_extra) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_extra ∪ v6StepDKbB Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_extra ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hPath_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      let q := if isB then s31cNegOrthoPathB s else r2bOrthoPathA s
      (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∉ K_extra) :
    ∃ ε_cap : ℝ, 0 < ε_cap ∧ ε_cap ≤ 1 / 8 ∧
      ∀ r_hi : ℝ, 1 < r_hi → r_hi ≤ 1 + ε_cap →
        ∃ D_μ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_μ (boundaryS1ToD2 z) =
            (S1.t l).torusMap j (if isB then
              torusThickMap torusBaseE0 s31cNegOrthoS1.1 (r_hi • (-(z.1 : Euc 2)))
            else
              torusThickMap s31cNegOrthoS1.1 torusBaseE0 (r_hi • z.1))) ∧
          Disjoint (Set.range D_μ)
            (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_μ ⊆ U_shell := by
  classical
  let γ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    if isB then s31cNegOrthoPathB else r2bOrthoPathA
  have hγ_props :
      γ 0 = (if isB then (r2bBaseE0S1, s31cNegOrthoS1) else (s31cNegOrthoS1, r2bBaseE0S1)) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      (∀ s : unitInterval, γ s ∈ torusPunctured2D) ∧
      (∀ s : unitInterval, ∃ t : ℝ, -Real.pi / 2 ≤ t ∧ t ≤ 0 ∧
        (γ s).1.1 = rotAngle2D t torusBaseE0) := by
    cases isB
    · obtain ⟨h0, h1, hmem, hnq⟩ := r2bOrthoPathA_props
      exact ⟨by dsimp only [γ]; simp only [Bool.false_eq_true, ↓reduceIte, h0, s31cNegOrthoS1_eq_r2bNegOrthoS1],
        h1, hmem, hnq⟩
    · obtain ⟨h0, h1, hmem, hnq⟩ := s31cNegOrthoPathB_props
      exact ⟨by dsimp only [γ]; simp only [↓reduceIte, h0], h1, hmem,
        fun s => ⟨0, by linarith [Real.pi_pos], le_rfl, hnq s⟩⟩
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s31c_v6StepDKbB_isClosed_c3 Qv
  have hγ_avoid : ∀ (s : unitInterval) (v : ClosedD2),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉ K_extra ∪ v6StepDKbB Qv := by
    intro s v hmem
    rcases hmem with hKe | hKb
    · exact hPath_avoid s v (by cases isB <;> simpa [γ] using hKe)
    · by_cases hQ : ‖(γ s).1.1 - torusBaseE0‖ ^ 2 + ‖(γ s).2.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2
      · exact Set.disjoint_left.mp (r2b_parTorus_innerQ_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt l j)
          ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v), ⟨⟨hγ_props.2.2.1 s, hQ⟩, trivial⟩, rfl⟩, rfl⟩
          (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hKb)
      · push Not at hQ
        have hk_kind := hKind l j
        have hk_ext := hExt l j
        cases hk : S1.kind l j with
        | localFill V fill h1 h2 h3 h4 h5 h6 =>
          rw [hk] at hk_kind
          have hyT : (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∈
              (S1.t l).torusMap j '' modelPuncturedTorus4D :=
            ⟨torusThickMap (γ s).1.1 (γ s).2.1 v.1, ⟨(γ s, v), ⟨hγ_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩
          rcases Set.mem_iUnion.mp hKb with ⟨m, p, hp⟩
          exact Set.disjoint_left.mp hk_kind.2 hyT
            (Or.inr (Set.mem_iUnion₂.mpr ⟨m, extra05_capBIdx Qv m, p.1,
              (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p ▸ hp⟩))
        | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
          rw [hk] at hk_kind hk_ext
          obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
          obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
          have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
          have hv_lt : ‖v.1‖ < 1 + ε_ext := by linarith
          have hv54 : ∀ i : Fin 2, |v.1 i| < 5 / 4 := fun i => by
            have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 i).trans hv1; linarith
          rw [(hExt_eq (γ s).1 (γ s).2 v.1 hQ hv_lt).2] at hKb
          obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := hγ_props.2.2.2 s
          change (Qv.Q.cornerChart m).chart.scaledEmbed
            (swarmParTorusMap sgn α ρ (torusThickMap (γ s).1.1 (γ s).2.1 v.1)) ∈ _ at hKb
          rw [ht_eq] at hKb
          exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            ht_lo ht_hi (γ s).2 (hv54 0) (hv54 1) hKb
  obtain ⟨ε₀, hε₀0, hSmall_raw⟩ :=
    r2b_stage1_str_torus_cap_path_uncond Qv hLift ownProbe S1 hS1_own S2_r1 S' l j
      γ hγ_props.2.2.1 hγ_props.2.1 (hK_cl.union hKbB_cl) hU_open
      hSph_avoid hSph_shell hBase_avoid_noOwn hS1_shell hγ_avoid
  obtain ⟨ε_self, hεself0, _, hself⟩ := r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  let K_0 : Set Euc4 := (fun v : ClosedD2 => torusThickMap (γ 0).1.1 (γ 0).2.1 v.1) '' Set.univ
  have hK0_cpt : IsCompact K_0 :=
    isCompact_univ.image (s32c_torusThickMap_continuous.comp
      ((continuous_const.prodMk continuous_const).prodMk continuous_subtype_val))
  let U_0 : Set Euc4 := (S1.t l).torusOpenDom j ∩ (S1.t l).torusMap j ⁻¹' (U_shell ∩ K_extraᶜ)
  have hU0_open : IsOpen U_0 :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (hU_open.inter hK_cl.isOpen_compl)
  have hK0_sub : K_0 ⊆ U_0 := by
    rintro _ ⟨v, _, rfl⟩
    have hmem : torusThickMap (γ 0).1.1 (γ 0).2.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨(γ 0, v), ⟨hγ_props.2.2.1 0, trivial⟩, rfl⟩
    refine ⟨(S1.t l).htor_dom j hmem, ?_, fun hKe => hγ_avoid 0 v (Or.inl hKe)⟩
    exact hS1_shell (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hmem, rfl⟩))
  obtain ⟨r_0, hr0_pos, hr0_sub⟩ := hK0_cpt.exists_thickening_subset_open hU0_open hK0_sub
  have hQ0_gt : (7 / 16 : ℝ) ^ 2 < ‖(γ 0).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 0).2.1 - torusBaseE0‖ ^ 2 := by
    have hneg_sq : ‖s31cNegOrthoS1.1 - torusBaseE0‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [s31cNegOrthoS1, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
    rw [hγ_props.1]; cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, r2bBaseE0S1, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
      rw [hneg_sq]; norm_num
    · simp only [↓reduceIte, r2bBaseE0S1, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      rw [hneg_sq]; norm_num
  have hex_bB0 : ∃ ε_b : ℝ, 0 < ε_b ∧ ε_b ≤ 1 / 8 ∧
      ∀ s : ℝ, 1 < s → s ≤ 1 + ε_b → ∀ w : BoundaryS1,
        (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 (s • w.1)) ∉ v6StepDKbB Qv := by
    have hk_kind := hKind l j
    have hk_ext := hExt l j
    cases hk : S1.kind l j with
    | localFill V fill h1 h2 h3 h4 h5 h6 =>
      obtain ⟨ε_lf, hεlf0, hεlf8, hlf⟩ :=
        v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill h1 h2 h3 h4 h5 h6 hk
      refine ⟨ε_lf, hεlf0, hεlf8, fun s hs1 hsle w hmem => ?_⟩
      have hwn := norm_eq_one_of_boundaryS1 w
      exact Set.disjoint_left.mp (hlf ε_lf hεlf0 le_rfl).2.2
        ⟨_, ⟨(γ 0, s • w.1), ⟨hγ_props.2.2.1 0, mem_closedBall_zero_iff.mpr
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]; linarith)⟩, rfl⟩, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      rw [hk] at hk_kind hk_ext
      obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
      obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
      refine ⟨min (ε_ext / 2) (1 / 8 : ℝ), lt_min (half_pos hεext0) (by norm_num), min_le_right _ _,
        fun s hs1 hsle w hmem => ?_⟩
      have hwn := norm_eq_one_of_boundaryS1 w
      have hrad : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]
      have hlt_ext : ‖s • w.1‖ < 1 + ε_ext := by
        have h1 : min (ε_ext / 2) (1 / 8 : ℝ) ≤ ε_ext / 2 := min_le_left _ _
        rw [hrad]; linarith
      have hlt54 : ∀ i : Fin 2, |(s • w.1) i| < 5 / 4 := fun i => by
        have h1 : min (ε_ext / 2) (1 / 8 : ℝ) ≤ 1 / 8 := min_le_right _ _
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) i).trans_eq hrad
        linarith
      rw [(hExt_eq (γ 0).1 (γ 0).2 (s • w.1) hQ0_gt hlt_ext).2] at hmem
      obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := hγ_props.2.2.2 0
      change (Qv.Q.cornerChart m).chart.scaledEmbed
        (swarmParTorusMap sgn α ρ (torusThickMap (γ 0).1.1 (γ 0).2.1 (s • w.1))) ∈ _ at hmem
      rw [ht_eq] at hmem
      exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        ht_lo ht_hi (γ 0).2 (hlt54 0) (hlt54 1) hmem
  obtain ⟨ε_b, hεb0, hεb8, hbB0⟩ := hex_bB0
  let ε_cap : ℝ := min (min ε_self ε_b) (min r_0 (1 / 8 : ℝ))
  have hεcap0 : 0 < ε_cap := lt_min (lt_min hεself0 hεb0) (lt_min hr0_pos (by norm_num))
  have hεcap8 : ε_cap ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε_cap, hεcap0, hεcap8, fun r_hi hrhi1 hrhi_le => ?_⟩
  let ε_t : ℝ := r_hi - 1
  have hεt0 : 0 < ε_t := by linarith
  have hεt_cap : ε_t ≤ ε_cap := by linarith
  let ε₁ : ℝ := min ε₀ ε_t
  have hε₁0 : 0 < ε₁ := lt_min hε₀0 hεt0
  have hε₁_le : ε₁ ≤ ε_t := min_le_right _ _
  obtain ⟨D_raw, hDraw_b, hDraw_d, hDraw_s⟩ := hSmall_raw ε₁ hε₁0 (min_le_left _ _)
  let negB : BoundaryS1 → BoundaryS1 := fun z =>
    ⟨-z.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
  let hnegD2_mem : ∀ w : ClosedD2, -w.1 ∈ Metric.closedBall (0 : Euc 2) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp w.2
  let negD2 : C(ClosedD2, ClosedD2) :=
    ⟨fun w => ⟨-w.1, hnegD2_mem w⟩,
     Continuous.subtype_mk (continuous_subtype_val : Continuous fun w : ClosedD2 => (w : Euc 2)).neg hnegD2_mem⟩
  let D₁ : C(ClosedD2, M) := if isB then D_raw.comp negD2 else D_raw
  have hD1_b : ∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
      (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε₁) • (if isB then (negB z).1 else z.1))) := by
    intro z; cases isB
    · simp only [D₁, Bool.false_eq_true, ↓reduceIte, hDraw_b z]
    · simp only [D₁, ↓reduceIte, ContinuousMap.comp_apply]
      have hneg_eq : negD2 (boundaryS1ToD2 z) = boundaryS1ToD2 (negB z) := by apply Subtype.ext; rfl
      rw [hneg_eq, hDraw_b (negB z)]
  have hD1_d : Disjoint (Set.range D₁) (K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) := by
    refine hDraw_d.mono_left ?_
    rintro _ ⟨w, rfl⟩; cases isB
    · exact ⟨w, rfl⟩
    · exact ⟨negD2 w, rfl⟩
  have hD1_s : Set.range D₁ ⊆ U_shell := by
    rintro _ ⟨w, rfl⟩; cases isB
    · exact hDraw_s ⟨w, rfl⟩
    · exact hDraw_s ⟨negD2 w, rfl⟩
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * r_hi + (t : ℝ) * (1 + ε₁)
  have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ r_hi := fun t => by
    dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
  have hCollar_dom : ∀ (t : unitInterval) (z : BoundaryS1),
      torusThickMap (γ 0).1.1 (γ 0).2.1 (rad t • (if isB then (negB z).1 else z.1)) ∈ (S1.t l).torusOpenDom j ∧
      (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 (rad t • (if isB then (negB z).1 else z.1))) ∉
        K_extra ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∧
      (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 (rad t • (if isB then (negB z).1 else z.1))) ∈ U_shell := by
    intro t z
    let w' : BoundaryS1 := if isB then negB z else z
    have hEq_w' : (if isB then (negB z).1 else z.1) = w'.1 := by cases isB <;> rfl
    rw [hEq_w']
    have hs1 : 1 < rad t := (hrad_b t).1
    have hs_cap : rad t - 1 ≤ ε_cap := by linarith [(hrad_b t).2]
    have hs_self : rad t - 1 ≤ ε_self := hs_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hs_b : rad t ≤ 1 + ε_b := by linarith [hs_cap.trans ((min_le_left _ _).trans (min_le_right _ _))]
    have hs_r0 : rad t - 1 ≤ r_0 := hs_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hwn' := norm_eq_one_of_boundaryS1 w'
    have hth : torusThickMap (γ 0).1.1 (γ 0).2.1 (rad t • w'.1) ∈ Metric.thickening r_0 K_0 := by
      refine Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ 0).1.1 (γ 0).2.1 w'.1,
        ⟨⟨w'.1, mem_closedBall_zero_iff.mpr hwn'.le⟩, trivial, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hvd : ‖rad t • w'.1 - w'.1‖ = rad t - 1 := by
        rw [show rad t • w'.1 - w'.1 = (rad t - 1) • w'.1 by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by linarith), hwn', mul_one]
      calc ‖torusThickMap (γ 0).1.1 (γ 0).2.1 (rad t • w'.1) - torusThickMap (γ 0).1.1 (γ 0).2.1 w'.1‖
          ≤ (1 / 2 : ℝ) * ‖rad t • w'.1 - w'.1‖ := s31c_norm_torusThickMap_sub_v_c3 (γ 0).1 (γ 0).2 _ _
        _ < r_0 := by linarith
    have hU := hr0_sub hth
    have hS1 := (hself (γ 0) (hγ_props.2.2.1 0) w' (rad t - 1) (by linarith) hs_self).2
    rw [show 1 + (rad t - 1) = rad t by ring] at hS1
    refine ⟨hU.1, ?_, hU.2.1⟩
    rintro ((hKe | hKb) | hOwn)
    · exact hU.2.2 hKe
    · exact hbB0 (rad t) hs1 hs_b w' hKb
    · exact hS1 hOwn
  have hrad_cont : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hdir_cont : Continuous (fun z : BoundaryS1 => if isB then (negB z).1 else z.1) := by
    cases isB
    · exact continuous_subtype_val
    · exact (continuous_subtype_val : Continuous fun z : BoundaryS1 => (z : Euc 2)).neg
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 (rad p.1 • (if isB then (negB p.2).1 else p.2.1))),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const.prodMk continuous_const).prodMk
           ((hrad_cont.comp continuous_fst).smul (hdir_cont.comp continuous_snd))))
       fun p => (hCollar_dom p.1 p.2).1⟩
  let γ_b : C(BoundaryS1, M) :=
    ⟨fun z => H_rad (0, z), H_rad.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨D_μ, hDμ_b, hDμ_sub⟩ := swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
    (fun _ => rfl)
    (fun z => by
      change (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 (rad 1 • _)) = D₁ (boundaryS1ToD2 z)
      rw [hD1_b z]; simp [rad])
  refine ⟨D_μ, fun z => ?_, ?_, ?_⟩
  · rw [hDμ_b z]
    change (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 (rad 0 • _)) = _
    have hrad0 : rad 0 = r_hi := by simp [rad]
    rw [hrad0, hγ_props.1]; cases isB <;> rfl
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hBad
    rcases hDμ_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hD1_d ⟨w', hw'⟩ hBad
    · rw [← hEq] at hBad; exact (hCollar_dom t z).2.1 hBad
  · rintro _ ⟨w, rfl⟩
    rcases hDμ_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hD1_s ⟨w', hw'⟩
    · rw [← hEq]; exact (hCollar_dom t z).2.2

end Stage1NegOrthoCap

/-! ## Section 2: Live Stage-2 Anchor Corridor Square Cap (`s31c_stage2_anchor_corridor_cap_sq`) -/

section Stage2AnchorCorridorCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Live Stage-2 Anchor Vertical-Corridor Square Cap (`s31c_stage2_anchor_corridor_cap_sq`)**:
Instantiates `S31C_02B.s31c_stage2_base_seam_corridor_cap_sq` unconditionally on
`G := (if isB then S2_r1.GB l j else S2_r1.GA l j).stage`, certifying `U_shell`-containment by
inserting `U_shellᶜ` into `K_avoid`! -/
theorem s31c_stage2_anchor_corridor_cap_sq
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_avoid ∪ v6StepDKbB Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_avoid ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid) :
    let G : SmoothModelSurfaceStage4D
      (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j) :=
      s31cS2Stage S2_r1 l j isB
    ∃ (s₀ ε_G θ_rot : ℝ),
      0 < s₀ ∧ s₀ < 1 / 4 ∧ 0 < ε_G ∧ ε_G < 1 / 4 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ ε_G →
        ∃ C_anc : Euc 2 → M,
          ContinuousOn C_anc r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry,
            euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + r₀) • rotAngle2D θ_rot (r2bProjS1 u).1) ∈ G.baseOpenDom ∧
            C_anc u = G.baseMap (euc2ProdToEuc4 ((1 - s₀) • s31cNegOrthoS1.1, (1 + r₀) • rotAngle2D θ_rot (r2bProjS1 u).1))) ∧
          Disjoint (C_anc '' r2bUnitSq)
            (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) ∧
          C_anc '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, C_anc u ∈ v6StepDKMB Qv W3.toV2.M_B →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_anc (WithLp.toLp 2 ![u 0, v']) ∉ v6StepDKbB Qv) := by
  classical
  let G : SmoothModelSurfaceStage4D
    (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j) :=
    s31cS2Stage S2_r1 l j isB
  have hSeam : G.toThickened.thickening ∩ (S1.T l).stage.toThickened.thickening =
      Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
    cases isB
    · simpa [G, s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GA l j)] using S2_r1.seamA l j
    · simpa [G, s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GB l j)] using S2_r1.seamB l j
  have hG_cl : IsClosed G.toThickened.thickening := G.toThickened.isCompact_thickening.isClosed
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) :=
    (v6attack_stepD_obs_and_lf_4d Qv hLift S1 S2_r1 W3.toV2.M_B W3.toV2.validMB.hCollar W3.toV2.validMB.hSmall
      (extra05_topCap S2_r1) W3.toV2.hTop_small).2.2.2.2.1
  let K_avoid' : Set M := K_avoid ∪ U_shellᶜ
  have hKavoid'_cl : IsClosed K_avoid' := hK_cl.union hU_open.isClosed_compl
  -- Step 1: Discharge `hDμ_exists` via Section 1 with `K_extra := K_avoid' ∪ G.toThickened.thickening`:
  have hSph_disj_G : Disjoint (Set.range (S'.sphere l).core) G.toThickened.thickening := by
    have hs2 := S'.hDisj_s2Body l l j
    cases isB
    · dsimp only [G, s31cS2Stage]; rw [← s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GA l j)]; exact hs2.mono_right subset_union_left
    · dsimp only [G, s31cS2Stage]; rw [← s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GB l j)]; exact hs2.mono_right subset_union_right
  have hBase_noG : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉ G.toThickened.thickening := by
    intro u hu hret v hGmem
    have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
      ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
    have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inl hy_ret
    have hy_bdry : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
      rw [← hSeam]; exact ⟨hGmem, hy_S1⟩
    have hy_tor : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
        (S1.t l).torusMap j '' modelPuncturedTorus4D := by
      have hsub : Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map ⊆
          (S1.T l).stage.torusMap j '' modelPuncturedTorus4D := by
        cases isB
        · exact ((S1.T l).stage.basisA_subset_bdry j).trans Set.sdiff_subset
        · exact ((S1.T l).stage.basisB_subset_bdry j).trans Set.sdiff_subset
      have hTeq : (S1.T l).stage.torusMap j = (S1.t l).torusMap j := rfl
      rw [← hTeq]; exact hsub hy_bdry
    have hinter : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
        (S1.B.base l).F (S1.ρ l) ''
          (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j}) := by
      rw [← (S1.t l).hbase_inter_torus j]; exact ⟨hy_ret, hy_tor⟩
    rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    have hOK := (S1.B.base l).chartOK (S1.ρ l)
    have hmem1 : handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v) ∈
        handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} :=
      ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩
    have hmem2 : handleToEuc4 p ∈
        handleToEuc4 '' {p : StandardHandle | ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} :=
      ⟨p, fun m => by
        by_cases hmj : m = j
        · subst hmj; exact le_of_eq hpj.symm
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj
          have htri := norm_sub_norm_le ((S1.C l).u m - (S1.C l).u j) (p.1.1 - (S1.C l).u j)
          rw [show ((S1.C l).u m - (S1.C l).u j) - (p.1.1 - (S1.C l).u j) = (S1.C l).u m - p.1.1 by abel,
              norm_sub_rev ((S1.C l).u m) p.1.1, show ‖p.1.1 - (S1.C l).u j‖ = (S1.δ l).1 j from hpj] at htri
          linarith, rfl⟩
    have hze := hOK.2.2.2.2.1 hmem2 hmem1 hEq
    have hu_eq : p.1.1 = u := by
      have := congrArg euc4FstCLM hze
      simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hpj' : ‖(p.1 : Euc 2) - (S1.C l).u j‖ = (S1.δ l).1 j := hpj
    rw [hu_eq] at hpj'; linarith [hret j]
  have hPath_noG : ∀ (s : unitInterval) (v : ClosedD2),
      let q := if isB then s31cNegOrthoPathB s else r2bOrthoPathA s
      (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∉ G.toThickened.thickening := by
    intro s v q hGmem
    have hq_mem : q ∈ torusPunctured2D := by
      cases isB
      · exact r2bOrthoPathA_props.2.2.1 s
      · exact s31cNegOrthoPathB_props.2.2.1 s
    have hzq_mpt : torusThickMap q.1.1 q.2.1 v.1 ∈ modelPuncturedTorus4D :=
      ⟨(q, v), ⟨hq_mem, trivial⟩, rfl⟩
    have hy_S1 : (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hzq_mpt, rfl⟩)
    have hy_bdry : (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
      rw [← hSeam]; exact ⟨hGmem, hy_S1⟩
    rcases hy_bdry with ⟨p, hp⟩
    have hTeq : (S1.T l).stage.torusMap j = (S1.t l).torusMap j := rfl
    have hp_eq : (S1.t l).torusMap j (if isB then torusBasisBMap p else torusBasisAMap p) =
        (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) := by
      cases isB
      · have h1 := (S1.T l).stage.basisA_eq j p
        rw [hTeq] at h1; simpa [h1] using hp
      · have h1 := (S1.T l).stage.basisB_eq j p
        rw [hTeq] at h1; simpa [h1] using hp
    have hzp_mpt : (if isB then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D := by
      have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hp2 : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have h0le : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans hp2; linarith
      have hcos0 : 0 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp h0le).1, Real.pi_gt_three],
          by linarith [(abs_le.mp h0le).2, Real.pi_gt_three]⟩
      have hanti_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [rotAngle2D, torusAntiE0, torusBaseE0, PiLp.sub_apply, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (Real.sin ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) * (-1) + Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) * 0)]
      cases isB
      · refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
            rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩),
          ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
            rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2
        nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
      · refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
            rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
          ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
            rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
          ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2
        nlinarith [sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]
    have hzeq := (S1.t l).htor_inj j hzp_mpt hzq_mpt hp_eq
    have hv_b : ∀ i : Fin 2, |v.1 i| ≤ 1 := fun i =>
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 i).trans (mem_closedBall_zero_iff.mp v.2)
    have h0le : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    have hcos0 : 0 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp h0le).1, Real.pi_gt_three],
        by linarith [(abs_le.mp h0le).2, Real.pi_gt_three]⟩
    cases isB
    · have hup := congrArg (fun z => (r2bTorusUnpackPhi z) 0) hzeq
      let θp : BoundaryS1 := ⟨p.1.1.1, p.2⟩
      let φp : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
        rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
      have h1 := (r2bTorusUnpack_torusThickMap (θ := θp) (φ := φp)
        (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0).trans_eq
              (by rw [norm_rotAngle2D, norm_torusBaseE0]); linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 1).trans_eq
              (by rw [norm_rotAngle2D, norm_torusBaseE0]); linarith [(abs_le.mp this).1])).2.2.2
      have h2 := (r2bTorusUnpack_torusThickMap (θ := q.1) (φ := q.2) (v := v.1)
        (by linarith [(abs_le.mp (hv_b 0)).1]) (by linarith [(abs_le.mp (hv_b 1)).1])).2.2.2
      change (r2bTorusUnpackPhi (torusThickMap θp.1 φp.1 (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0))) 0 =
        (r2bTorusUnpackPhi (torusThickMap q.1.1 q.2.1 v.1)) 0 at hup
      rw [h1, h2] at hup
      have hq2 : q.2.1 = torusBaseE0 := rfl
      rw [hq2] at hup
      change (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 = torusBaseE0 0 at hup
      simp only [rotAngle2D, torusAntiE0, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero] at hup
      linarith
    · have hup := congrArg (fun z => (r2bTorusUnpackTheta z) 0) hzeq
      let θp : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
        rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
      let φp : BoundaryS1 := ⟨p.1.1.1, p.2⟩
      have h1 := (r2bTorusUnpack_torusThickMap (θ := θp) (φ := φp)
        (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 0).trans_eq
              (by rw [norm_rotAngle2D, norm_torusAntiE0]); linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0) 1).trans_eq
              (by rw [norm_rotAngle2D, norm_torusAntiE0]); linarith [(abs_le.mp this).1])).2.2.1
      have h2 := (r2bTorusUnpack_torusThickMap (θ := q.1) (φ := q.2) (v := v.1)
        (by linarith [(abs_le.mp (hv_b 0)).1]) (by linarith [(abs_le.mp (hv_b 1)).1])).2.2.1
      change (r2bTorusUnpackTheta (torusThickMap θp.1 φp.1 (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0))) 0 =
        (r2bTorusUnpackTheta (torusThickMap q.1.1 q.2.1 v.1)) 0 at hup
      rw [h1, h2] at hup
      have hq1 : q.1.1 = torusBaseE0 := rfl
      rw [hq1] at hup
      change (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0) 0 = torusBaseE0 0 at hup
      simp only [rotAngle2D, torusAntiE0, torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero] at hup
      linarith
  obtain ⟨ε_cap, hεcap0, hεcap8, hDμ_cap⟩ :=
    s31c_stage1_str_negOrtho_cap_nobB Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1 S' l j isB
      (K_extra := K_avoid' ∪ G.toThickened.thickening) (hKavoid'_cl.union hG_cl) hU_open
      (by
        rw [Set.disjoint_left]; intro y hy hBad
        rcases hBad with ((hKa | hUc) | hGm) | hKb
        · exact Set.disjoint_left.mp hSph_avoid hy (Or.inl hKa)
        · exact hUc (hSph_shell hy)
        · exact Set.disjoint_left.mp hSph_disj_G hy hGm
        · exact Set.disjoint_left.mp hSph_avoid hy (Or.inr hKb))
      hSph_shell
      (fun u hu hret v hBad => by
        rcases hBad with ((hKa | hUc) | hGm) | hKb
        · exact hBase_avoid_noOwn u hu hret v (Or.inl hKa)
        · exfalso; apply hUc; apply hS1_shell; rw [S1.stage1_thickening_eq l]
          exact Or.inl ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m => (hret m).le, rfl⟩, rfl⟩
        · exact (hBase_noG u hu hret v hGm).elim
        · exact hBase_avoid_noOwn u hu hret v (Or.inr hKb))
      hS1_shell
      (fun s v hBad => by
        let q := if isB then s31cNegOrthoPathB s else r2bOrthoPathA s
        have hq_mem : q ∈ torusPunctured2D := by
          cases isB
          · exact r2bOrthoPathA_props.2.2.1 s
          · exact s31cNegOrthoPathB_props.2.2.1 s
        have hyT : (S1.t l).torusMap j (torusThickMap q.1.1 q.2.1 v.1) ∈
            (S1.t l).torusMap j '' modelPuncturedTorus4D :=
          ⟨torusThickMap q.1.1 q.2.1 v.1, ⟨(q, v), ⟨hq_mem, trivial⟩, rfl⟩, rfl⟩
        rcases hBad with (hKa | hUc) | hGm
        · exact Set.disjoint_left.mp hTor_avoid hyT hKa
        · exact hUc (hS1_shell (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hyT⟩)))
        · exact hPath_noG s v hGm)
  -- Step 2: Discharge `hCor_exists` for both `.localFill` and `.parallelTorus`:
  have hex_cor : ∃ ε_cor : ℝ, 0 < ε_cor ∧ ε_cor ≤ 1 / 8 ∧
      ∀ r : ℝ, 1 < r → r ≤ 1 + ε_cor →
        ∀ (α x y : ℝ), (|y| ≤ 1 / 2 ∨ α = 0) →
          let zT : Euc4 := if isB then
              torusThickMap (-(r2bUnitCircle y : Euc 2)) (rotAngle2D α s31cNegOrthoS1.1)
                (r • (-(r2bUnitCircle x : Euc 2)))
            else
              torusThickMap (rotAngle2D α s31cNegOrthoS1.1) (-(r2bUnitCircle y : Euc 2))
                (r • (r2bUnitCircle x : Euc 2))
          zT ∈ (S1.t l).torusOpenDom j →
          (|x| ≤ 1 / 4 ∨ (α = 0 ∧ x = Real.pi)) →
          (S1.t l).torusMap j zT ∉ v6StepDKbB Qv := by
    have hQ_gt : ∀ (α y : ℝ), (|y| ≤ 1 / 2 ∨ α = 0) →
        let θ : BoundaryS1 := if isB then ⟨-(r2bUnitCircle y : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
          else ⟨rotAngle2D α s31cNegOrthoS1.1, by
            rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
        let φ : BoundaryS1 := if isB then ⟨rotAngle2D α s31cNegOrthoS1.1, by
            rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
          else ⟨-(r2bUnitCircle y : Euc 2), by
            rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      intro α y hyα θ φ
      have hneg_ge : |y| ≤ 1 / 2 → (1 : ℝ) ≤ ‖-(r2bUnitCircle y : Euc 2) - torusBaseE0‖ ^ 2 := fun hy => by
        have hcos : 0 ≤ Real.cos y :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hy).1, Real.pi_gt_three],
            by linarith [(abs_le.mp hy).2, Real.pi_gt_three]⟩
        have h0 : (-(r2bUnitCircle y : Euc 2) - torusBaseE0) 0 = -Real.cos y - 1 := by
          simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
        have hle := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(r2bUnitCircle y : Euc 2) - torusBaseE0) 0
        rw [h0] at hle
        have habs : (1 : ℝ) ≤ |-Real.cos y - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
        nlinarith [norm_nonneg (-(r2bUnitCircle y : Euc 2) - torusBaseE0)]
      have hortho_ge : α = 0 → (2 : ℝ) ≤ ‖rotAngle2D α s31cNegOrthoS1.1 - torusBaseE0‖ ^ 2 := fun hα => by
        subst hα; rw [rotAngle2D_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [s31cNegOrthoS1, torusBaseE0]; norm_num
      rcases hyα with hy | hα
      · have h1 := hneg_ge hy
        cases isB
        · dsimp only [θ, φ]; simp only [Bool.false_eq_true, ↓reduceIte]
          nlinarith [sq_nonneg ‖rotAngle2D α s31cNegOrthoS1.1 - torusBaseE0‖]
        · dsimp only [θ, φ]; simp only [↓reduceIte]
          nlinarith [sq_nonneg ‖rotAngle2D α s31cNegOrthoS1.1 - torusBaseE0‖]
      · have h2 := hortho_ge hα
        cases isB
        · dsimp only [θ, φ]; simp only [Bool.false_eq_true, ↓reduceIte]
          nlinarith [sq_nonneg ‖-(r2bUnitCircle y : Euc 2) - torusBaseE0‖]
        · dsimp only [θ, φ]; simp only [↓reduceIte]
          nlinarith [sq_nonneg ‖-(r2bUnitCircle y : Euc 2) - torusBaseE0‖]
    cases hk : S1.kind l j with
    | localFill V fill h1 h2 h3 h4 h5 h6 =>
      obtain ⟨ε_lf, hεlf0, hεlf8, hlf⟩ :=
        v0_stage1_localFill_collar_clear_capBdy Qv hLift S1 hKind l j V fill h1 h2 h3 h4 h5 h6 hk
      refine ⟨ε_lf, hεlf0, hεlf8, fun r hr1 hrle α x y hyα _ _ hmem => ?_⟩
      let θ : BoundaryS1 := if isB then ⟨-(r2bUnitCircle y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        else ⟨rotAngle2D α s31cNegOrthoS1.1, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      let φ : BoundaryS1 := if isB then ⟨rotAngle2D α s31cNegOrthoS1.1, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
        else ⟨-(r2bUnitCircle y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      let v : Euc 2 := r • (if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2))
      have hQ := hQ_gt α y hyα
      have hvn : ‖v‖ ≤ 1 + 2 * ε_lf := by
        dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_eq_one_of_boundaryS1, mul_one]; linarith
        · simp only [↓reduceIte, norm_neg, norm_eq_one_of_boundaryS1, mul_one]; linarith
      have hz_eq : (if isB then torusThickMap (-(r2bUnitCircle y : Euc 2)) (rotAngle2D α s31cNegOrthoS1.1)
          (r • (-(r2bUnitCircle x : Euc 2))) else torusThickMap (rotAngle2D α s31cNegOrthoS1.1)
          (-(r2bUnitCircle y : Euc 2)) (r • (r2bUnitCircle x : Euc 2))) = torusThickMap θ.1 φ.1 v := by
        dsimp only [θ, φ, v]; cases isB <;> rfl
      rw [hz_eq] at hmem
      exact Set.disjoint_left.mp (hlf ε_lf hεlf0 le_rfl).2.2
        ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v),
          ⟨show (1 / 16 : ℝ) ≤ _ by linarith, mem_closedBall_zero_iff.mpr hvn⟩, rfl⟩, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
    | parallelTorus m sgn α_p ρ_par hα hρ0 hρ hA hB =>
      obtain ⟨ε_ext, hεext0, hwide⟩ :=
        r2b_stage2_parTorus_wide_corridor_of_extClear Qv hLift hCorner_pw S1 hExt l j m sgn α_p ρ_par hα hρ0 hρ hA hB hk
      let ε_cor : ℝ := min (ε_ext / 2) (1 / 16 : ℝ)
      refine ⟨ε_cor, lt_min (half_pos hεext0) (by norm_num), (min_le_right _ _).trans (by norm_num),
        fun r hr1 hrle α x y hyα _ hx hmem => ?_⟩
      let θ : BoundaryS1 := if isB then ⟨-(r2bUnitCircle y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        else ⟨rotAngle2D α s31cNegOrthoS1.1, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      let φ : BoundaryS1 := if isB then ⟨rotAngle2D α s31cNegOrthoS1.1, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
        else ⟨-(r2bUnitCircle y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hQ := hQ_gt α y hyα
      have hx' : |x| ≤ 2 / 5 ∨ x = Real.pi := hx.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr h.2)
      have hε_pos : 0 < r - 1 := by linarith
      have hε_lt : r - 1 < min ε_ext (1 / 8 : ℝ) := lt_min
        (by have h1 : ε_cor ≤ ε_ext / 2 := min_le_left _ _; linarith)
        (by have h1 : ε_cor ≤ 1 / 16 := min_le_right _ _; linarith)
      have hnot := hwide (r - 1) hε_pos hε_lt θ φ hQ isB x hx'
      rw [show 1 + (r - 1) = r by ring] at hnot
      have hz_eq : (if isB then torusThickMap (-(r2bUnitCircle y : Euc 2)) (rotAngle2D α s31cNegOrthoS1.1)
          (r • (-(r2bUnitCircle x : Euc 2))) else torusThickMap (rotAngle2D α s31cNegOrthoS1.1)
          (-(r2bUnitCircle y : Euc 2)) (r • (r2bUnitCircle x : Euc 2))) =
          torusThickMap θ.1 φ.1 (r • (if isB then -(r2bUnitCircle x : Euc 2) else (r2bUnitCircle x : Euc 2))) := by
        dsimp only [θ, φ]; cases isB <;> rfl
      rw [hz_eq] at hmem
      exact hnot (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hmem)
  obtain ⟨ε_cor, hεcor0, hεcor8, hCor_fn⟩ := hex_cor
  -- Step 3: Call `S31C_02B.s31c_stage2_base_seam_corridor_cap_sq` with `ε_max := min ε_cap ε_cor`!
  let ε_max : ℝ := min ε_cap ε_cor
  have hεmax0 : 0 < ε_max := lt_min hεcap0 hεcor0
  have hεmax8 : ε_max ≤ 1 / 8 := (min_le_left _ _).trans hεcap8
  obtain ⟨s₀, ε_G, θ_rot, hs₀0, hs₀4, hεG0, hεG4, hCanc⟩ :=
    s31c_stage2_base_seam_corridor_cap_sq Qv hLift S1 l j isB G hSeam hεmax0 hεmax8
      hKavoid'_cl hKMB_cl
      (by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨w, v⟩, _, rfl⟩, rfl⟩ hBad
        have hq_mem : (if isB then (w, s31cNegOrthoS1) else (s31cNegOrthoS1, w)) ∈ torusPunctured2D := by
          cases isB
          · exact s31c_negOrtho_mem_torusPunctured2D_left w
          · exact s31c_negOrtho_mem_torusPunctured2D_right w
        have hyT : (S1.t l).torusMap j
            (if isB then torusThickMap w.1 s31cNegOrthoS1.1 v.1 else torusThickMap s31cNegOrthoS1.1 w.1 v.1) ∈
            (S1.t l).torusMap j '' modelPuncturedTorus4D := by
          refine ⟨_, ⟨((if isB then (w, s31cNegOrthoS1) else (s31cNegOrthoS1, w)), v), ⟨hq_mem, trivial⟩, ?_⟩, rfl⟩
          cases isB <;> rfl
        rcases hBad with (hKa | hUc) | hMB
        · exact Set.disjoint_left.mp hTor_avoid hyT hKa
        · exact hUc (hS1_shell (by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hyT⟩)))
        · rcases Set.mem_iUnion.mp hMB with ⟨k, hk⟩
          exact Set.disjoint_left.mp (W3.toV2.hTor_clear_exact k l j) hyT (Or.inr hk))
      (fun r hr1 hrle => hCor_fn r hr1 (by have h1 : ε_max ≤ ε_cor := min_le_right _ _; linarith))
      (fun r_hi hrhi1 hrhi_le => by
        obtain ⟨D_μ, hDμ_b, hDμ_d, _⟩ := hDμ_cap r_hi hrhi1 (by have h1 : ε_max ≤ ε_cap := min_le_left _ _; linarith)
        refine ⟨D_μ, hDμ_b, hDμ_d.mono_right ?_⟩
        rintro y (((hKa' | hKb) | hGm) | hS1)
        · exact Or.inl (Or.inl (Or.inl hKa'))
        · exact Or.inl (Or.inr hKb)
        · exact Or.inl (Or.inl (Or.inr hGm))
        · exact Or.inr hS1)
  refine ⟨s₀, ε_G, θ_rot, hs₀0, hs₀4, hεG0, hεG4, fun r₀ hr₀0 hr₀_le => ?_⟩
  obtain ⟨C_anc, hCc, hCb, hCd, hCv⟩ := hCanc r₀ hr₀0 hr₀_le
  refine ⟨C_anc, hCc, hCb,
    hCd.mono_right (by rintro y ((hKa | hG) | hS1); exact Or.inl (Or.inl (Or.inl hKa)); exact Or.inl (Or.inr hG); exact Or.inr hS1),
    fun y hy => by
      by_contra hnot
      exact Set.disjoint_left.mp hCd hy (Or.inl (Or.inl (Or.inr hnot))),
    hCv⟩

end Stage2AnchorCorridorCap

/-! ## Section 3: Universal Square-Collar Gluer & Stage-2 Base/Torus Slide Corridor Caps -/

section Stage2SlideCorridorCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: `rotAngle2D (θ + π) (r2bReflS1 z) = rotAngle2D θ !₂[-(z 0), z 1]`. -/
lemma s31c_rotAngle2D_add_pi_refl (θ : ℝ) (z : BoundaryS1) :
    rotAngle2D (θ + Real.pi) (r2bReflS1 z).1 =
      rotAngle2D θ (WithLp.toLp 2 ![-(z.1 : Euc 2) 0, (z.1 : Euc 2) 1]) := by
  ext i; fin_cases i
  · change Real.cos (θ + Real.pi) * z.1 0 - Real.sin (θ + Real.pi) * (-(z.1 1)) =
      Real.cos θ * (-(z.1 0)) - Real.sin θ * z.1 1
    rw [Real.cos_add_pi, Real.sin_add_pi]; ring
  · change Real.sin (θ + Real.pi) * z.1 0 + Real.cos (θ + Real.pi) * (-(z.1 1)) =
      Real.sin θ * (-(z.1 0)) + Real.cos θ * z.1 1
    rw [Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Helper: `r2bProjS1 (c • u) = r2bProjS1 u` for `0 < c` and `u ≠ 0`. -/
lemma s31c_r2bProjS1_pos_smul {c : ℝ} (hc : 0 < c) {u : Euc 2} (hu : u ≠ 0) :
    r2bProjS1 (c • u) = r2bProjS1 u := by
  have hcu : c • u ≠ 0 := smul_ne_zero hc.ne' hu
  apply Subtype.ext
  simp only [r2bProjS1, dite_eq_right hcu, dite_eq_right hu]
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

/-- Helper: `r2bProjS1 !₂[-u 0, u 1]` has value `!₂[-(r2bProjS1 u).1 0, (r2bProjS1 u).1 1]` for `u ≠ 0`. -/
lemma s31c_r2bProjS1_flipX {u : Euc 2} (hu : u ≠ 0) :
    (r2bProjS1 (WithLp.toLp 2 ![-(u 0), u 1]) : Euc 2) =
      WithLp.toLp 2 ![-(r2bProjS1 u : Euc 2) 0, (r2bProjS1 u : Euc 2) 1] := by
  let u' : Euc 2 := WithLp.toLp 2 ![-(u 0), u 1]
  have hnorm : ‖u'‖ = ‖u‖ := by
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [u', Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u', norm_nonneg u]
  have hu' : u' ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; exact hu (norm_eq_zero.mp hnorm.symm)
  change (r2bProjS1 u' : Euc 2) = _
  simp only [r2bProjS1, dite_eq_right hu', dite_eq_right hu, hnorm]
  ext i; fin_cases i
  · change ‖u‖⁻¹ * (-(u 0)) = -(‖u‖⁻¹ * u 0); ring
  · rfl

/-- **Universal Square-Collar Gluer Preserving `hG_vert` (`s31c_corridor_sq_collar_glue`)**:
Glues any `K_bB ∪ K_MB`-free continuous collar `H_col : C(unitInterval × BoundaryS1, M)` from
`z ↦ F_out (s31cSqOfS1 z)` to `z ↦ F_in (rotAngle2D θ_eff (w_sgn z))` onto an inner corridor cap
`C_anc` on `r2bUnitSq` (matching `F_in (rotAngle2D θ_rot (r2bProjS1 u))` on `r2bUnitSqBdry`),
handling BOTH `sgn = true` (`u ↦ C_anc (2 • u)`) and `sgn = false` (`u ↦ C_anc !₂[-2 * u 0, 2 * u 1]`)
and preserving the internal vertical corridor condition `hG_vert` verbatim! -/
theorem s31c_corridor_sq_collar_glue
    {C_anc F_in F_out : Euc 2 → M} {θ_rot : ℝ} (sgn : Bool) {K_bB K_MB : Set M}
    (hC_cont : ContinuousOn C_anc r2bUnitSq)
    (hC_bdry : ∀ u ∈ r2bUnitSqBdry, C_anc u = F_in (rotAngle2D θ_rot (r2bProjS1 u).1))
    (hC_vert : ∀ u ∈ r2bUnitSq, C_anc u ∈ K_MB →
      ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_anc (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)
    (H_col : C(unitInterval × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H_col (0, z) = F_out (s31cSqOfS1 z))
    (hH1 : ∀ z : BoundaryS1,
      H_col (1, z) = F_in (rotAngle2D (if sgn then θ_rot else θ_rot + Real.pi)
        (if sgn then z else r2bReflS1 z).1))
    (hH_clear : Disjoint (Set.range H_col) (K_bB ∪ K_MB)) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = F_out u) ∧
      G '' r2bUnitSq ⊆ Set.range H_col ∪ C_anc '' r2bUnitSq ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let flipX : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![-(u 0), u 1]
  have hflipX_cont : Continuous flipX :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hflipX_sq : ∀ u ∈ r2bUnitSq, flipX u ∈ r2bUnitSq := fun u ⟨h0, h1⟩ => by
    constructor
    · change |-(u 0)| ≤ 1; rwa [abs_neg]
    · exact h1
  let C_sgn : Euc 2 → M := if sgn then C_anc else fun u => C_anc (flipX u)
  have hCsgn_cont : ContinuousOn C_sgn r2bUnitSq := by
    cases sgn
    · exact hC_cont.comp hflipX_cont.continuousOn hflipX_sq
    · exact hC_cont
  have hCsgn_img : C_sgn '' r2bUnitSq ⊆ C_anc '' r2bUnitSq := by
    rintro _ ⟨u, hu, rfl⟩; cases sgn
    · exact ⟨flipX u, hflipX_sq u hu, rfl⟩
    · exact ⟨u, hu, rfl⟩
  have hCsgn_bdry : ∀ u ∈ r2bUnitSqBdry, C_sgn u = H_col (1, r2bProjS1 u) := fun u hu => by
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0] at hu
      have : max |(0 : Euc 2) 0| |(0 : Euc 2) 1| = 1 := hu
      simp at this
    rw [hH1 (r2bProjS1 u)]
    cases sgn
    · simp only [C_sgn, Bool.false_eq_true, ↓reduceIte]
      have hfu_bdry : flipX u ∈ r2bUnitSqBdry := by
        change max |-(u 0)| |u 1| = 1; rw [abs_neg]; exact hu
      rw [hC_bdry (flipX u) hfu_bdry, s31c_rotAngle2D_add_pi_refl, s31c_r2bProjS1_flipX hu_ne]
    · simp only [C_sgn, ↓reduceIte, hC_bdry u hu]
  have hCsgn_vert : ∀ u ∈ r2bUnitSq, C_sgn u ∈ K_MB →
      ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_sgn (WithLp.toLp 2 ![u 0, v']) ∉ K_bB := by
    intro u hu hMB v' hv'
    cases sgn
    · simp only [C_sgn, Bool.false_eq_true, ↓reduceIte] at hMB ⊢
      exact hC_vert (flipX u) (hflipX_sq u hu) hMB v' hv'
    · exact hC_vert u hu hMB v' hv'
  let Msq : Euc 2 → ℝ := fun u => max |u 0| |u 1|
  have hMsq_cont : Continuous Msq :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs.max
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs
  let tCol : Euc 2 → unitInterval := fun u =>
    ⟨max 0 (min 1 (2 * (1 - Msq u))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have htCol_cont : Continuous tCol :=
    (continuous_const.max (continuous_const.min (continuous_const.mul (continuous_const.sub hMsq_cont)))).subtype_mk _
  let G : Euc 2 → M := fun u =>
    if Msq u ≤ 1 / 2 then C_sgn ((2 : ℝ) • u) else H_col (tCol u, r2bProjS1 u)
  let S_in : Set (Euc 2) := {u ∈ r2bUnitSq | Msq u ≤ 1 / 2}
  let S_out : Set (Euc 2) := {u ∈ r2bUnitSq | 1 / 2 ≤ Msq u}
  have hSin_cl : IsClosed S_in :=
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)).inter
      (isClosed_le hMsq_cont continuous_const)
  have hSout_cl : IsClosed S_out :=
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)).inter
      (isClosed_le continuous_const hMsq_cont)
  have h2u_sq : ∀ u ∈ S_in, (2 : ℝ) • u ∈ r2bUnitSq := fun u ⟨_, hm⟩ => by
    constructor
    · change |2 * u 0| ≤ 1; rw [abs_mul, abs_of_pos zero_lt_two]; linarith [le_max_left |u 0| |u 1|]
    · change |2 * u 1| ≤ 1; rw [abs_mul, abs_of_pos zero_lt_two]; linarith [le_max_right |u 0| |u 1|]
  have hG_match_half : ∀ u : Euc 2, Msq u = 1 / 2 → C_sgn ((2 : ℝ) • u) = H_col (tCol u, r2bProjS1 u) := by
    intro u hm
    have hu_ne : u ≠ 0 := by intro h0; rw [h0] at hm; simp [Msq] at hm
    have h2u_bdry : (2 : ℝ) • u ∈ r2bUnitSqBdry := by
      change max |2 * u 0| |2 * u 1| = 1
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, ← mul_max_of_nonneg _ _ zero_le_two]
      change 2 * Msq u = 1; linarith
    have ht1 : tCol u = 1 := by apply Subtype.ext; change max 0 (min 1 (2 * (1 - Msq u))) = 1; rw [hm]; norm_num
    rw [hCsgn_bdry ((2 : ℝ) • u) h2u_bdry, ht1, s31c_r2bProjS1_pos_smul zero_lt_two hu_ne]
  have hG_cont : ContinuousOn G r2bUnitSq := by
    have hcov : r2bUnitSq = S_in ∪ S_out := by
      ext u; simp only [S_in, S_out, mem_union, mem_ofPred_eq]
      exact ⟨fun hu => (le_total (Msq u) (1 / 2)).elim (fun h => Or.inl ⟨hu, h⟩) (fun h => Or.inr ⟨hu, h⟩),
        fun h => h.elim And.left And.left⟩
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hSin_cl hSout_cl
    · exact (hCsgn_cont.comp (continuous_id.const_smul (2 : ℝ)).continuousOn h2u_sq).congr
        fun u hu => by dsimp only [G]; exact ite_eq_left hu.2
    · have hSout_ne : S_out ⊆ {u : Euc 2 | u ≠ 0} := fun u ⟨_, hm⟩ h0 => by
        rw [h0] at hm; simp [Msq] at hm; linarith
      have hH_on : ContinuousOn (fun u => H_col (tCol u, r2bProjS1 u)) S_out :=
        H_col.continuous.comp_continuousOn
          (htCol_cont.continuousOn.prodMk (r2bProjS1_continuousOn_ne_zero.mono hSout_ne))
      refine hH_on.congr fun u hu => ?_
      dsimp only [G]; split_ifs with hle
      · exact hG_match_half u (le_antisymm hle hu.2)
      · rfl
  refine ⟨G, hG_cont, ?_, ?_, ?_⟩
  · intro u hu
    have hm1 : Msq u = 1 := hu
    have hnot : ¬ Msq u ≤ 1 / 2 := by linarith
    dsimp only [G]; rw [ite_eq_right hnot]
    have ht0 : tCol u = 0 := by apply Subtype.ext; change max 0 (min 1 (2 * (1 - Msq u))) = 0; rw [hm1]; norm_num
    rw [ht0, hH0 (r2bProjS1 u), s31cSqOfS1_r2bProjS1 hu]
  · rintro _ ⟨u, hu, rfl⟩
    dsimp only [G]; split_ifs with hle
    · exact Or.inr (hCsgn_img ⟨(2 : ℝ) • u, h2u_sq u ⟨hu, hle⟩, rfl⟩)
    · exact Or.inl ⟨(tCol u, r2bProjS1 u), rfl⟩
  · intro u hu hMB v' hv'
    have hu_in : Msq u ≤ 1 / 2 := by
      by_contra hnot
      dsimp only [G] at hMB; rw [ite_eq_right hnot] at hMB
      exact Set.disjoint_left.mp hH_clear ⟨(tCol u, r2bProjS1 u), rfl⟩ (Or.inr hMB)
    dsimp only [G] at hMB; rw [ite_eq_left hu_in] at hMB
    let q' : Euc 2 := WithLp.toLp 2 ![u 0, v']
    by_cases hq'_in : Msq q' ≤ 1 / 2
    · dsimp only [G]; rw [ite_eq_left hq'_in]
      have h2q : (2 : ℝ) • q' = WithLp.toLp 2 ![((2 : ℝ) • u) 0, 2 * v'] := by
        ext i; fin_cases i <;> simp [q']
      rw [h2q]
      have hv'_lo : -1 / 2 ≤ v' := by
        have : |v'| ≤ 1 / 2 := (le_max_right |u 0| |v'|).trans hq'_in
        linarith [(abs_le.mp this).1]
      exact hCsgn_vert ((2 : ℝ) • u) (h2u_sq u ⟨hu, hu_in⟩) hMB (2 * v')
        ⟨by linarith, by change 2 * v' ≤ 2 * u 1; linarith [hv'.2]⟩
    · dsimp only [G]; rw [ite_eq_right hq'_in]
      intro hKb
      exact Set.disjoint_left.mp hH_clear ⟨(tCol q', r2bProjS1 q'), rfl⟩ (Or.inl hKb)

/-- **Stage-2 Base Slide-to-Anchor Corridor Homotopy (`s31c_stage2_base_slide_corridor_cap_sq`)**:
Given a live Stage-2 body `G := (if isB then S2_r1.GB l j else S2_r1.GA l j).stage`, any interior
base point `x₀` (`‖x₀‖ < 1`, `∀ j₂, punctureRadius < ‖x₀ - punctureCenter j₂‖`), and a target
collar radius `ε_base > 0` whose fiber segment `[1, 1 + ε_base]` at `x₀` avoids `K_avoid ∪ K_bB ∪ K_MB ∪ S1.T l`
and stays in `U_shell` (with `G.baseMap` injective on the `ε_base`-collar of `puncturedDiscBase`),
slides `z ↦ G.baseMap (x₀, (1 + ε_base) • w_sgn z)` along a puncture-avoiding path in `ball 0 1`
onto `s31c_stage2_anchor_corridor_cap_sq`! -/
theorem s31c_stage2_base_slide_corridor_cap_sq
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_avoid ∪ v6StepDKbB Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hG_shell : (s31cS2Stage S2_r1 l j isB).toThickened.thickening ⊆ U_shell)
    (hG_open_avoid : Disjoint
      ((s31cS2Stage S2_r1 l j isB).toThickened.thickening \
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map)
      K_avoid)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_avoid ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid)
    {x₀ : Euc 2}
    (hx₀_lt1 : ‖x₀‖ < 1)
    (hx₀_punc : ∀ j₂ : Fin (s31cS2Stage S2_r1 l j isB).toThickened.genus,
      punctureRadius (s31cS2Stage S2_r1 l j isB).toThickened.genus <
        ‖x₀ - punctureCenter (s31cS2Stage S2_r1 l j isB).toThickened.genus j₂‖)
    {ε_base : ℝ} (hεb0 : 0 < ε_base)
    (hRad_x0 : ∀ (s : ℝ), 1 < s → s ≤ 1 + ε_base → ∀ w : BoundaryS1,
      let G := s31cS2Stage S2_r1 l j isB
      euc2ProdToEuc4 (x₀, s • w.1) ∈ G.baseOpenDom ∧
      G.baseMap (euc2ProdToEuc4 (x₀, s • w.1)) ∉
        K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
          (S1.T l).stage.toThickened.thickening ∧
      G.baseMap (euc2ProdToEuc4 (x₀, s • w.1)) ∈ U_shell)
    (sgn : Bool) :
    let G := s31cS2Stage S2_r1 l j isB
    ∃ C_sq : Euc 2 → M,
      ContinuousOn C_sq r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry,
        C_sq u = G.baseMap (euc2ProdToEuc4 (x₀,
          (1 + ε_base) • (if sgn then r2bProjS1 u else r2bReflS1 (r2bProjS1 u)).1))) ∧
      Disjoint (C_sq '' r2bUnitSq)
        (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) ∧
      C_sq '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, C_sq u ∈ v6StepDKMB Qv W3.toV2.M_B →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_sq (WithLp.toLp 2 ![u 0, v']) ∉ v6StepDKbB Qv) := by
  classical
  let G := s31cS2Stage S2_r1 l j isB
  let g : ℕ := G.toThickened.genus
  have hg_pos : 1 ≤ g := G.genus_pos
  have hSeam : G.toThickened.thickening ∩ (S1.T l).stage.toThickened.thickening =
      Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
    cases isB
    · simpa [G, s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GA l j)] using S2_r1.seamA l j
    · simpa [G, s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GB l j)] using S2_r1.seamB l j
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s31c_v6StepDKbB_isClosed_c3 Qv
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) :=
    (v6attack_stepD_obs_and_lf_4d Qv hLift S1 S2_r1 W3.toV2.M_B W3.toV2.validMB.hCollar W3.toV2.validMB.hSmall
      (extra05_topCap S2_r1) W3.toV2.hTop_small).2.2.2.2.1
  have hS1_cl : IsClosed (S1.T l).stage.toThickened.thickening := (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have hGtor_cl : IsClosed (⋃ j₂ : Fin g, G.torusMap j₂ '' modelPuncturedTorus4D) :=
    isClosed_iUnion_of_finite fun j₂ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((G.contMDiffOn_torusMap j₂).continuousOn.mono (G.torus_subset_dom j₂))).isClosed
  -- Step 1: Anchor corridor cap `C_anc` at `(1 - s₀) • s31cNegOrthoS1`:
  obtain ⟨s₀, ε_G, θ_rot, hs₀0, hs₀4, hεG0, hεG4, hCanc⟩ :=
    s31c_stage2_anchor_corridor_cap_sq Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
      S2_r1 W3 S' l j isB hK_cl hU_open hSph_avoid hSph_shell hS1_shell hBase_avoid_noOwn hTor_avoid
  let x_anc : Euc 2 := (1 - s₀) • s31cNegOrthoS1.1
  have hxanc_norm : ‖x_anc‖ = 1 - s₀ := by
    dsimp only [x_anc]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  have hxanc_punc : ∀ j₂ : Fin g, punctureRadius g < ‖x_anc - punctureCenter g j₂‖ := fun j₂ => by
    by_contra hle; push Not at hle
    have := punctureBall_norm_lt_quarter hg_pos j₂ hle
    linarith
  -- Step 2: Puncture-avoiding path `α` in `ball 0 1` from `x₀` to `x_anc`:
  have hPunc_in : ∀ j₂ : Fin g, ‖punctureCenter g j₂‖ + punctureRadius g < 1 := fun j₂ => by
    have h0 : ‖punctureCenter g j₂ + punctureRadius g • torusBaseE0 - punctureCenter g j₂‖ ≤ punctureRadius g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg_pos).le, norm_torusBaseE0, mul_one]
    have hq := punctureBall_norm_lt_quarter hg_pos j₂ (by rw [sub_self, norm_zero]; exact (punctureRadius_pos hg_pos).le)
    have hr : punctureRadius g ≤ 1 / 16 := by
      unfold punctureRadius
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hPunc_gap : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := by
    intro j₁ j₂ hne
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0 : (punctureCenter g j₁) 0 - (punctureCenter g j₂) 0 =
        (2 * ((j₁.1 : ℝ) - (j₂.1 : ℝ))) / (8 * (g : ℝ)) := by
      simp only [punctureCenter, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring
    have hne' : (j₁.1 : ℤ) ≠ (j₂.1 : ℤ) := fun h => hne (Fin.ext (Int.ofNat.inj h))
    have habs : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      have : (1 : ℤ) ≤ |(j₁.1 : ℤ) - (j₂.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne')
      exact_mod_cast this
    have hsep0 : 1 / (4 * (g : ℝ)) ≤ |(punctureCenter g j₁) 0 - (punctureCenter g j₂) 0| := by
      rw [h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (g : ℝ)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm : 2 / (8 * (g : ℝ)) = 1 / (4 * (g : ℝ)) := by field_simp [hg'.ne']; ring
      rw [← hm]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsep : 1 / (4 * (g : ℝ)) ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
      hsep0.trans (by simpa using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (punctureCenter g j₁ - punctureCenter g j₂) 0))
    have h2r : punctureRadius g + punctureRadius g = 1 / (8 * (g : ℝ)) := by
      unfold punctureRadius; field_simp [hg'.ne']; ring
    have hlt8 : (1 : ℝ) / (8 * (g : ℝ)) < 1 / (4 * (g : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  obtain ⟨α, hα0, hα1, hα_in⟩ := s32c_puncturedDisk_path_avoiding_balls
    (fun _ => punctureRadius_pos hg_pos) hPunc_in hPunc_gap hx₀_lt1 (by linarith) hx₀_punc hxanc_punc
  -- Step 3: Pick uniform `r₀ ≤ min ε_base ε_G` so the slide tube along `α` avoids ALL obstacles + `G`!
  have hhandle_cont : Continuous handleToEuc4 :=
    euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ := r2b_injOn_open_nhds_of_compact G.isOpen_baseOpenDom
    ((isCompact_puncturedDiscBase g hg_pos).image hhandle_cont) G.base_subset_dom
    G.contMDiffOn_baseMap G.bij_fderiv_baseMap G.injOn_base
  let K_path : Set Euc4 :=
    (fun p : unitInterval × ClosedD2 => euc2ProdToEuc4 (α p.1, p.2.1)) '' Set.univ
  have hKpath_cpt : IsCompact K_path :=
    isCompact_univ.image (euc2ProdToEuc4CLM.continuous.comp
      ((α.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  let Z_slide : Set M := K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪
    (S1.T l).stage.toThickened.thickening ∪ (⋃ j₂ : Fin g, G.torusMap j₂ '' modelPuncturedTorus4D)
  have hZslide_cl : IsClosed Z_slide :=
    (((hK_cl.union hKbB_cl).union hKMB_cl).union hS1_cl).union hGtor_cl
  let U_slide : Set Euc4 := G.baseOpenDom ∩ G.baseMap ⁻¹' (U_shell ∩ Z_slideᶜ)
  have hUslide_open : IsOpen U_slide :=
    G.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.isOpen_baseOpenDom
      (hU_open.inter hZslide_cl.isOpen_compl)
  have hKpath_sub : K_path ⊆ U_slide := by
    rintro _ ⟨⟨t, v⟩, _, rfl⟩
    have ht_in := hα_in t
    let p_h : StandardHandle := (⟨α t, mem_closedBall_zero_iff.mpr ht_in.1.le⟩, v)
    have hp_punc : p_h ∈ puncturedDiscBase g hg_pos := fun j₂ => (ht_in.2 j₂).le
    have hz_punc : euc2ProdToEuc4 (α t, v.1) ∈ handleToEuc4 '' puncturedDiscBase g hg_pos :=
      ⟨p_h, hp_punc, rfl⟩
    have hy_G : G.baseMap (euc2ProdToEuc4 (α t, v.1)) ∈ G.toThickened.thickening := by
      rw [G.thickening_eq]; exact Or.inl ⟨_, hz_punc, rfl⟩
    have hy_not_bdry : G.baseMap (euc2ProdToEuc4 (α t, v.1)) ∉
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
      rintro ⟨a, ha⟩
      have ha_punc : a.1 ∈ puncturedDiscBase g hg_pos := outerAnnulus_subset_puncturedDiscBase g hg_pos
        (by change (1 / 4 : ℝ) ≤ ‖(a.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp a.2]; norm_num)
      have hEq := G.injOn_base ⟨a.1, ha_punc, rfl⟩ hz_punc (by rw [G.agrees_b a, ha])
      have hu_eq : (a.1.1 : Euc 2) = α t := by
        have := congrArg euc4FstCLM hEq
        simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have ha1 : ‖(a.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
      rw [hu_eq] at ha1; linarith [ht_in.1]
    refine ⟨G.base_subset_dom hz_punc, hG_shell hy_G, ?_⟩
    rintro ((((hKa | hKb) | hMB) | hS1) | hTor)
    · exact Set.disjoint_left.mp hG_open_avoid ⟨hy_G, hy_not_bdry⟩ hKa
    · have hopen := W3.openBody_clear_v6KbB l j
      cases isB
      · exact Set.disjoint_left.mp hopen.1 ⟨by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hy_G, hy_not_bdry⟩ hKb
      · exact Set.disjoint_left.mp hopen.2 ⟨by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hy_G, hy_not_bdry⟩ hKb
    · rcases Set.mem_iUnion.mp hMB with ⟨k, hk⟩
      have hclr := W3.toV2.hS2Body_clear_exact k l j
      cases isB
      · exact Set.disjoint_left.mp hclr.1 (by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hy_G) (Or.inr hk)
      · exact Set.disjoint_left.mp hclr.2 (by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hy_G) (Or.inr hk)
    · exact hy_not_bdry (by rw [← hSeam]; exact ⟨hy_G, hS1⟩)
    · rcases Set.mem_iUnion.mp hTor with ⟨j₂, hj₂⟩
      have hinter : G.baseMap (euc2ProdToEuc4 (α t, v.1)) ∈ G.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
        rw [← G.base_inter_torus j₂]; exact ⟨⟨_, hz_punc, rfl⟩, hj₂⟩
      rcases hinter with ⟨_, ⟨p, hpj₂, rfl⟩, hEq⟩
      have hp_in : p ∈ puncturedDiscBase g hg_pos := fun j₃ => by
        by_cases hj : j₃ = j₂
        · subst hj; exact le_of_eq hpj₂.symm
        · have hgap := hPunc_gap hj
          have htri := norm_sub_norm_le (punctureCenter g j₃ - punctureCenter g j₂) (p.1.1 - punctureCenter g j₂)
          rw [show (punctureCenter g j₃ - punctureCenter g j₂) - (p.1.1 - punctureCenter g j₂) =
                punctureCenter g j₃ - p.1.1 by abel,
              norm_sub_rev (punctureCenter g j₃) p.1.1,
              show ‖p.1.1 - punctureCenter g j₂‖ = punctureRadius g from hpj₂] at htri
          linarith
      have hze := G.injOn_base ⟨p, hp_in, rfl⟩ hz_punc hEq
      have hu_eq : p.1.1 = α t := by
        have := congrArg euc4FstCLM hze
        simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hpj₂' : ‖(p.1 : Euc 2) - punctureCenter g j₂‖ = punctureRadius g := hpj₂
      rw [hu_eq] at hpj₂'; linarith [ht_in.2 j₂]
  obtain ⟨r_sl, hrsl0, hrsl_sub⟩ := hKpath_cpt.exists_thickening_subset_open hUslide_open hKpath_sub
  let r₀ : ℝ := min (min ε_base ε_G) (min (r_inj / 2) (r_sl / 2))
  have hr₀0 : 0 < r₀ := lt_min (lt_min hεb0 hεG0) (lt_min (half_pos hrinj0) (half_pos hrsl0))
  have hr₀_eb : r₀ ≤ ε_base := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_eG : r₀ ≤ ε_G := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_inj : r₀ < r_inj := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hrinj0)
  have hr₀_sl : r₀ < r_sl := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hrsl0)
  obtain ⟨C_anc, hCc, hCb, hCd, hCs, hCv⟩ := hCanc r₀ hr₀0 hr₀_eG
  -- Helper: any point `(α t, (1 + r₀) • w)` lies in `G.baseOpenDom`, in `U_shell`, and misses `Z_slide ∪ G.toThickened.thickening`!
  have hSlide_pt : ∀ (t : unitInterval) (w : BoundaryS1),
      euc2ProdToEuc4 (α t, (1 + r₀) • w.1) ∈ G.baseOpenDom ∧
      G.baseMap (euc2ProdToEuc4 (α t, (1 + r₀) • w.1)) ∉
        K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
          (S1.T l).stage.toThickened.thickening ∧
      G.baseMap (euc2ProdToEuc4 (α t, (1 + r₀) • w.1)) ∈ U_shell := by
    intro t w
    have hwn := norm_eq_one_of_boundaryS1 w
    have hdist : dist (euc2ProdToEuc4 (α t, (1 + r₀) • w.1)) (euc2ProdToEuc4 (α t, w.1)) = r₀ := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (α t, (1 + r₀) • w.1) - euc2ProdToEuc4 (α t, w.1) =
          euc2ProdToEuc4 (0, r₀ • w.1) := by
        ext i; fin_cases i <;> (simp [euc2ProdToEuc4]; try ring)
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (0, r₀ • w.1)‖ ^ 2 = ‖r₀ • w.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]
      have hrn : ‖r₀ • w.1‖ = r₀ := by rw [norm_smul, Real.norm_of_nonneg hr₀0.le, hwn, mul_one]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, r₀ • w.1)), norm_nonneg (r₀ • w.1)]
    have hth_sl : euc2ProdToEuc4 (α t, (1 + r₀) • w.1) ∈ Metric.thickening r_sl K_path :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (α t, w.1),
        ⟨(t, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), trivial, rfl⟩, hdist.trans_lt hr₀_sl⟩
    have hU := hrsl_sub hth_sl
    have hth_inj : euc2ProdToEuc4 (α t, (1 + r₀) • w.1) ∈
        Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hg_pos) :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (α t, w.1),
        ⟨(⟨α t, mem_closedBall_zero_iff.mpr (hα_in t).1.le⟩, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩),
          fun j₂ => ((hα_in t).2 j₂).le, rfl⟩, hdist.trans_lt hr₀_inj⟩
    refine ⟨hU.1, ?_, hU.2.1⟩
    rintro ((((hKa | hKb) | hMB) | hGm) | hS1)
    · exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inl hKa))))
    · exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inr hKb))))
    · exact hU.2.2 (Or.inl (Or.inl (Or.inr hMB)))
    · rw [G.thickening_eq] at hGm
      rcases hGm with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hTor
      · have hze := hrinj (Metric.self_subset_thickening hrinj0 _ ⟨p, hp, rfl⟩) hth_inj hEq
        have hv_eq : (p.2 : Euc 2) = (1 + r₀) • w.1 := by
          have := congrArg euc4SndCLM hze
          simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hvn : ‖(1 + r₀) • w.1‖ = 1 + r₀ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]
        linarith [mem_closedBall_zero_iff.mp p.2.2, hv_eq ▸ hvn]
      · exact hU.2.2 (Or.inr hTor)
    · exact hU.2.2 (Or.inl (Or.inr hS1))
  -- Step 4: Build 3-stage homotopy `H_col` (radial ramp `1 + ε_base → 1 + r₀`, path `α`, fiber twist `0 → θ_eff`):
  let w_sgn : BoundaryS1 → BoundaryS1 := fun z => if sgn then z else r2bReflS1 z
  have hwsgn_cont : Continuous w_sgn := by
    cases sgn
    · exact r2bReflS1_continuous
    · exact continuous_id
  let θ_eff : ℝ := if sgn then θ_rot else θ_rot + Real.pi
  let rad : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * (1 + ε_base) + (s : ℝ) * (1 + r₀)
  have hrad_b : ∀ s : unitInterval, 1 < rad s ∧ rad s ≤ 1 + ε_base := fun s => by
    dsimp only [rad]; constructor <;> nlinarith [s.2.1, s.2.2]
  have hrad_c : Continuous rad :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let H₁ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G.baseMap (euc2ProdToEuc4 (x₀, rad p.1 • (w_sgn p.2).1)),
     G.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((hrad_c.comp continuous_fst).smul
           (continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd)))))
       fun p => (hRad_x0 (rad p.1) (hrad_b p.1).1 (hrad_b p.1).2 (w_sgn p.2)).1⟩
  let H₂ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G.baseMap (euc2ProdToEuc4 (α p.1, (1 + r₀) • (w_sgn p.2).1)),
     G.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk
           ((continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd)).const_smul (1 + r₀))))
       fun p => (hSlide_pt p.1 (w_sgn p.2)).1⟩
  let rotB : unitInterval × BoundaryS1 → BoundaryS1 := fun p =>
    ⟨rotAngle2D ((p.1 : ℝ) * θ_eff) (w_sgn p.2).1, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
  have hrotB_val_c : Continuous (fun p : unitInterval × BoundaryS1 => (rotB p).1) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    have hc_ang : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ) * θ_eff) :=
      (continuous_subtype_val.comp continuous_fst).mul continuous_const
    have hc0 : Continuous (fun p : unitInterval × BoundaryS1 => (w_sgn p.2).1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd))
    have hc1 : Continuous (fun p : unitInterval × BoundaryS1 => (w_sgn p.2).1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd))
    fin_cases k
    · exact ((Real.continuous_cos.comp hc_ang).mul hc0).sub ((Real.continuous_sin.comp hc_ang).mul hc1)
    · exact ((Real.continuous_sin.comp hc_ang).mul hc0).add ((Real.continuous_cos.comp hc_ang).mul hc1)
  let H₃ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G.baseMap (euc2ProdToEuc4 (x_anc, (1 + r₀) • (rotB p).1)),
     G.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk (hrotB_val_c.const_smul (1 + r₀))))
       fun p => by rw [← hα1]; exact (hSlide_pt 1 (rotB p)).1⟩
  obtain ⟨H₁₂, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H₁ H₂ (fun z => by
    change G.baseMap (euc2ProdToEuc4 (x₀, rad 1 • (w_sgn z).1)) =
      G.baseMap (euc2ProdToEuc4 (α 0, (1 + r₀) • (w_sgn z).1))
    rw [hα0]; simp [rad])
  obtain ⟨H_col, hHcol_0, hHcol_1, hHcol_sub⟩ := r2b_homotopy_trans H₁₂ H₃ (fun z => by
    rw [hH12_1 z]
    change G.baseMap (euc2ProdToEuc4 (α 1, (1 + r₀) • (w_sgn z).1)) =
      G.baseMap (euc2ProdToEuc4 (x_anc, (1 + r₀) • (rotB (0, z)).1))
    rw [hα1]; congr 2; simp [rotB, rotAngle2D_zero])
  have hHcol_props : ∀ y ∈ Set.range H_col,
      y ∉ K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
        (S1.T l).stage.toThickened.thickening ∧ y ∈ U_shell := by
    intro y hy
    rcases hHcol_sub hy with h12 | ⟨p, rfl⟩
    · rcases hH12_sub h12 with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact (hRad_x0 (rad p.1) (hrad_b p.1).1 (hrad_b p.1).2 (w_sgn p.2)).2
      · exact (hSlide_pt p.1 (w_sgn p.2)).2
    · change G.baseMap (euc2ProdToEuc4 (x_anc, (1 + r₀) • (rotB p).1)) ∉ _ ∧
        G.baseMap (euc2ProdToEuc4 (x_anc, (1 + r₀) • (rotB p).1)) ∈ U_shell
      rw [← hα1]; exact (hSlide_pt 1 (rotB p)).2
  -- Step 5: Glue `H_col` onto `C_anc` via `s31c_corridor_sq_collar_glue`:
  let F_in : Euc 2 → M := fun v => G.baseMap (euc2ProdToEuc4 (x_anc, (1 + r₀) • v))
  let F_out : Euc 2 → M := fun u => G.baseMap (euc2ProdToEuc4 (x₀, (1 + ε_base) • (w_sgn (r2bProjS1 u)).1))
  obtain ⟨C_sq, hCsq_c, hCsq_b, hCsq_sub, hCsq_v⟩ :=
    s31c_corridor_sq_collar_glue (C_anc := C_anc) (F_in := F_in) (F_out := F_out) (θ_rot := θ_rot)
      sgn hCc (fun u hu => (hCb u hu).2) hCv H_col
      (fun z => by
        rw [hHcol_0 z, hH12_0 z]
        change G.baseMap (euc2ProdToEuc4 (x₀, rad 0 • (w_sgn z).1)) =
          G.baseMap (euc2ProdToEuc4 (x₀, (1 + ε_base) • (w_sgn (r2bProjS1 (s31cSqOfS1 z))).1))
        have hrad0 : rad 0 = 1 + ε_base := by simp [rad]
        have hproj : r2bProjS1 (s31cSqOfS1 z) = z := by
          have hz_ne : z.1 ≠ 0 := by intro h0; have := norm_eq_one_of_boundaryS1 z; rw [h0, norm_zero] at this; norm_num at this
          have hpos : 0 < (max |z.1 0| |z.1 1|)⁻¹ := inv_pos.mpr (s31cSqOfS1_max_pos z)
          change r2bProjS1 ((max |z.1 0| |z.1 1|)⁻¹ • z.1) = z
          rw [s31c_r2bProjS1_pos_smul hpos hz_ne]
          apply Subtype.ext
          simp only [r2bProjS1, dite_eq_right hz_ne, norm_eq_one_of_boundaryS1, inv_one, one_smul]
        rw [hrad0, hproj])
      (fun z => by
        rw [hHcol_1 z]
        change G.baseMap (euc2ProdToEuc4 (x_anc, (1 + r₀) • rotAngle2D ((1 : ℝ) * θ_eff) (w_sgn z).1)) = _
        rw [one_mul])
      (by
        rw [Set.disjoint_left]; intro y hy hBad
        have hp := (hHcol_props y hy).1
        rcases hBad with hKb | hMB
        · exact hp (Or.inl (Or.inl (Or.inl (Or.inr hKb))))
        · exact hp (Or.inl (Or.inl (Or.inr hMB))))
  refine ⟨C_sq, hCsq_c, hCsq_b, ?_, ?_, hCsq_v⟩
  · rw [Set.disjoint_left]; intro y hy hBad
    rcases hCsq_sub hy with hH | hC
    · have hp := (hHcol_props y hH).1
      rcases hBad with (hKa | hG) | hS1
      · exact hp (Or.inl (Or.inl (Or.inl (Or.inl hKa))))
      · exact hp (Or.inl (Or.inr hG))
      · exact hp (Or.inr hS1)
    · exact Set.disjoint_left.mp hCd hC hBad
  · intro y hy
    rcases hCsq_sub hy with hH | hC
    · exact (hHcol_props y hH).2
    · exact hCs hC

set_option maxHeartbeats 800000 in
/-- **Stage-2 Torus Slide-to-Anchor Corridor Cap (`s31c_stage2_torus_slide_corridor_cap_sq`)**:
Slides any interior Stage-2 torus meridian circle `G.torusMap j₂ (torusThickMap θ₀ φ₀ ((1 + ε_tor) • w_sgn z))`
along `s32c_puncturedTorus_path_to_seam` to the Stage-2 seam, crosses the seam onto `G.baseMap` via
`r2b_seam_normal_taylor` + `s32c_seam_radial_strip_avoids_torus`, and chains into
`s31c_stage2_base_slide_corridor_cap_sq`! -/
theorem s31c_stage2_torus_slide_corridor_cap_sq
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool)
    {K_avoid U_shell : Set M}
    (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) (K_avoid ∪ v6StepDKbB Qv))
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hG_shell : (s31cS2Stage S2_r1 l j isB).toThickened.thickening ⊆ U_shell)
    (hG_open_avoid : Disjoint
      ((s31cS2Stage S2_r1 l j isB).toThickened.thickening \
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map)
      K_avoid)
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_avoid ∪ v6StepDKbB Qv →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid)
    (j₂ : Fin (s31cS2Stage S2_r1 l j isB).toThickened.genus)
    {θ₀ φ₀ : BoundaryS1} (hθφ : (θ₀, φ₀) ∈ torusPunctured2D)
    {ε_tor : ℝ} (hεt0 : 0 < ε_tor)
    (hRad_tor : ∀ (s : ℝ), 1 < s → s ≤ 1 + ε_tor → ∀ w : BoundaryS1,
      let G := s31cS2Stage S2_r1 l j isB
      torusThickMap θ₀.1 φ₀.1 (s • w.1) ∈ G.torusOpenDom j₂ ∧
      G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∉
        K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
          (S1.T l).stage.toThickened.thickening ∧
      G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (s • w.1)) ∈ U_shell)
    (sgn : Bool) :
    let G := s31cS2Stage S2_r1 l j isB
    ∃ C_sq : Euc 2 → M,
      ContinuousOn C_sq r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry,
        C_sq u = G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1
          ((1 + ε_tor) • (if sgn then r2bProjS1 u else r2bReflS1 (r2bProjS1 u)).1))) ∧
      Disjoint (C_sq '' r2bUnitSq)
        (K_avoid ∪ G.toThickened.thickening ∪ (S1.T l).stage.toThickened.thickening) ∧
      C_sq '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, C_sq u ∈ v6StepDKMB Qv W3.toV2.M_B →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), C_sq (WithLp.toLp 2 ![u 0, v']) ∉ v6StepDKbB Qv) := by
  classical
  let G := s31cS2Stage S2_r1 l j isB
  let g : ℕ := G.toThickened.genus
  have hg_pos : 1 ≤ g := G.genus_pos
  have hSeam : G.toThickened.thickening ∩ (S1.T l).stage.toThickened.thickening =
      Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
    cases isB
    · simpa [G, s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GA l j)] using S2_r1.seamA l j
    · simpa [G, s31c_grope1_bodyCarrier_eq_thickening (S2_r1.GB l j)] using S2_r1.seamB l j
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s31c_v6StepDKbB_isClosed_c3 Qv
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) :=
    (v6attack_stepD_obs_and_lf_4d Qv hLift S1 S2_r1 W3.toV2.M_B W3.toV2.validMB.hCollar W3.toV2.validMB.hSmall
      (extra05_topCap S2_r1) W3.toV2.hTop_small).2.2.2.2.1
  have hS1_cl : IsClosed (S1.T l).stage.toThickened.thickening := (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  -- Stage-2 torus `j₂` avoids `Set.range bdry` (hence avoids `K_avoid ∪ v6StepDKbB ∪ v6StepDKMB ∪ S1.T l` and all other tori `j₃ ≠ j₂`!):
  have hTor_not_bdry : Disjoint (G.torusMap j₂ '' modelPuncturedTorus4D)
      (Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map) := by
    rw [Set.disjoint_left]; rintro y hyT ⟨a, ha⟩
    have ha_punc : a.1 ∈ puncturedDiscBase g hg_pos := outerAnnulus_subset_puncturedDiscBase g hg_pos
      (by change (1 / 4 : ℝ) ≤ ‖(a.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp a.2]; norm_num)
    have hyB : y ∈ G.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg_pos) :=
      ⟨handleToEuc4 a.1, ⟨a.1, ha_punc, rfl⟩, (G.agrees_b a).trans ha⟩
    have hinter : y ∈ G.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
      rw [← G.base_inter_torus j₂]; exact ⟨hyB, hyT⟩
    rcases hinter with ⟨_, ⟨p, hpj₂, rfl⟩, hEq⟩
    have hp_in : p ∈ puncturedDiscBase g hg_pos := s31c_punctureSeam_mem_base hg_pos hpj₂
    have hze := G.injOn_base ⟨p, hp_in, rfl⟩ ⟨a.1, ha_punc, rfl⟩ (hEq.trans ((G.agrees_b a).trans ha).symm)
    have hu_eq : p.1.1 = a.1.1 := by
      have := congrArg euc4FstCLM hze
      simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    have hlt := punctureBall_norm_lt_quarter hg_pos j₂ (le_of_eq hpj₂)
    rw [hu_eq, mem_sphere_zero_iff_norm.mp a.2] at hlt; norm_num at hlt
  let Z_otherT : Set M := ⋃ j₃ : {j₃ : Fin g // j₃ ≠ j₂}, G.torusMap j₃.1 '' modelPuncturedTorus4D
  have hZotherT_cl : IsClosed Z_otherT :=
    isClosed_iUnion_of_finite fun j₃ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((G.contMDiffOn_torusMap j₃.1).continuousOn.mono (G.torus_subset_dom j₃.1))).isClosed
  let Z_ext : Set M := K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪
    (S1.T l).stage.toThickened.thickening ∪ Z_otherT
  have hZext_cl : IsClosed Z_ext :=
    (((hK_cl.union hKbB_cl).union hKMB_cl).union hS1_cl).union hZotherT_cl
  have hTor_disj_Zext : Disjoint (G.torusMap j₂ '' modelPuncturedTorus4D) Z_ext := by
    rw [Set.disjoint_left]; intro y hyT hBad
    have hyG : y ∈ G.toThickened.thickening := by rw [G.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hyT⟩)
    have hnb := Set.disjoint_left.mp hTor_not_bdry hyT
    rcases hBad with ((((hKa | hKb) | hMB) | hS1) | hOT)
    · exact Set.disjoint_left.mp hG_open_avoid ⟨hyG, hnb⟩ hKa
    · have hopen := W3.openBody_clear_v6KbB l j
      cases isB
      · exact Set.disjoint_left.mp hopen.1 ⟨by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG, hnb⟩ hKb
      · exact Set.disjoint_left.mp hopen.2 ⟨by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG, hnb⟩ hKb
    · rcases Set.mem_iUnion.mp hMB with ⟨k, hk⟩
      have hclr := W3.toV2.hS2Body_clear_exact k l j
      cases isB
      · exact Set.disjoint_left.mp hclr.1 (by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG) (Or.inr hk)
      · exact Set.disjoint_left.mp hclr.2 (by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG) (Or.inr hk)
    · exact hnb (by rw [← hSeam]; exact ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hOT with ⟨⟨j₃, hj₃⟩, hj₃m⟩
      exact Set.disjoint_left.mp (G.torus_pw_disjoint hj₃.symm) hyT hj₃m
  -- Step 1: Path `γ` on `torusPunctured2D` from `(θ₀, φ₀)` to seam point `(θ_s, φ_s) = γ 1 ∈ torusPuncturedBdry`:
  obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hθφ
  let z_s : BoundaryS1 := (G.seamParam j₂).symm ⟨γ 1, hγ1⟩
  have hsp_eq : (G.seamParam j₂ z_s).1 = γ 1 := congrArg Subtype.val ((G.seamParam j₂).apply_symm_apply _)
  let u_s : Euc 2 := punctureCenter g j₂ + punctureRadius g • z_s.1
  -- Helper: `A_full := {u | ‖u‖ ≤ 1 ∧ ∀ j₃, punctureRadius g ≤ ‖u - punctureCenter g j₃‖}`!
  let A_full : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₃ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₃‖}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) = handleToEuc4 '' puncturedDiscBase g hg_pos := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨⟨⟨u, hu1⟩, ⟨v, hv⟩⟩, hup, rfl⟩
      exact ⟨(u, v), ⟨⟨mem_closedBall_zero_iff.mp hu1, hup⟩, hv⟩, rfl⟩
  have hAfull_cpt : IsCompact A_full := by
    have hcl : IsClosed A_full := by
      have hset : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
          ⋂ j₃ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₃‖} := by
        ext u; simp [A_full]
      rw [hset]
      exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun j₃ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun u hu => mem_closedBall_zero_iff.mpr hu.1
  have hseam_glue' : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • z.1, v) ∈ G.baseOpenDom ∧
      G.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • z.1, v)) =
        G.torusMap j₂ (torusThickMap (G.seamParam j₂ z).1.1.1 (G.seamParam j₂ z).1.2.1 v) := by
    intro z v hv
    let p_a : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
    have hpm : punctureSeamMap g hg_pos j₂ p_a ∈ puncturedDiscBase g hg_pos :=
      s31c_punctureSeam_mem_base hg_pos (by
        change ‖(punctureCenter g j₂ + punctureRadius g • z.1) - punctureCenter g j₂‖ = punctureRadius g
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg_pos).le,
          norm_eq_one_of_boundaryS1, mul_one])
    have hgl := G.seam_glue j₂ p_a
    exact ⟨G.base_subset_dom ⟨_, hpm, rfl⟩, hgl⟩
  -- Step 2: Uniform normal-shell clearance on `G.torusMap j₂` (avoids `G.baseMap` + `G.torusMap j₂` + `Z_ext`, stays in `U_shell`):
  have hTmax_pos : (0 : ℝ) < punctureRadius g / 2 := half_pos (punctureRadius_pos hg_pos)
  have hStrip_in_A : ∀ (z : BoundaryS1) (t : ℝ), 0 < t → t ≤ punctureRadius g / 2 →
      ‖punctureCenter g j₂ + (punctureRadius g + t) • z.1‖ < 1 ∧
      ∀ j₃ : Fin g, punctureRadius g < ‖(punctureCenter g j₂ + (punctureRadius g + t) • z.1) - punctureCenter g j₃‖ := by
    intro z t ht0 htle
    have hz1 := norm_eq_one_of_boundaryS1 z
    have hq := punctureBall_norm_lt_quarter hg_pos j₂ (by rw [sub_self, norm_zero]; exact (punctureRadius_pos hg_pos).le)
    have hr16 : punctureRadius g ≤ 1 / 16 := by
      unfold punctureRadius
      have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    constructor
    · have := norm_add_le (punctureCenter g j₂) ((punctureRadius g + t) • z.1)
      rw [norm_smul, Real.norm_of_nonneg (by linarith [punctureRadius_pos hg_pos]), hz1, mul_one] at this
      linarith
    · intro j₃
      by_cases hj : j₃ = j₂
      · subst hj; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [punctureRadius_pos hg_pos]), hz1, mul_one]; linarith
      · have hsep := s31c_punctureCenter_sep hg_pos hj
        have htri := norm_sub_norm_le (punctureCenter g j₃ - punctureCenter g j₂) ((punctureRadius g + t) • z.1)
        rw [show (punctureCenter g j₃ - punctureCenter g j₂) - (punctureRadius g + t) • z.1 =
              punctureCenter g j₃ - (punctureCenter g j₂ + (punctureRadius g + t) • z.1) by abel,
            norm_sub_rev (punctureCenter g j₃) (punctureCenter g j₂ + (punctureRadius g + t) • z.1),
            norm_smul, Real.norm_of_nonneg (by linarith [punctureRadius_pos hg_pos]), hz1, mul_one] at htri
        linarith [punctureRadius_pos hg_pos]
  obtain ⟨ε_nb, hεnb0, hnb⟩ := s32c_torus_normal_shell_avoids_base
    G.isOpen_baseOpenDom (G.isOpen_torusOpenDom j₂) G.contMDiffOn_baseMap (G.contMDiffOn_torusMap j₂)
    G.bij_fderiv_baseMap (G.bij_fderiv_torusMap j₂) hAfull_cpt
    (hAfull_eq ▸ G.base_subset_dom) (hAfull_eq ▸ G.injOn_base)
    (G.torus_subset_dom j₂) (G.injOn_torus j₂) (G.seamParam j₂) (punctureRadius_pos hg_pos)
    (fun _ hu => hu.2 j₂)
    (fun z => by
      have hz1 := norm_eq_one_of_boundaryS1 z
      have hdist : ‖(punctureCenter g j₂ + punctureRadius g • z.1) - punctureCenter g j₂‖ = punctureRadius g := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg_pos).le, hz1, mul_one]
      have hq := punctureBall_norm_lt_quarter hg_pos j₂ hdist.le
      exact ⟨by linarith, s31c_punctureSeam_mem_base hg_pos hdist⟩)
    (fun z v hv => (hseam_glue' z v hv).2)
    (by
      rw [hAfull_eq, G.base_inter_torus j₂]
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp_in : p ∈ puncturedDiscBase g hg_pos := s31c_punctureSeam_mem_base hg_pos hp
      exact ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp_in⟩, hp⟩, p.2.2⟩, rfl⟩, rfl⟩)
    (fun z => ⟨punctureRadius g / 2, hTmax_pos, fun t ht0 htle =>
      ⟨(hStrip_in_A z t ht0 htle).1.le, fun j₃ => ((hStrip_in_A z t ht0 htle).2 j₃).le⟩⟩)
  -- Step 3: Seam radial strip clearance (`s32c_seam_radial_strip_avoids_torus`) & seam normal Taylor (`r2b_seam_normal_taylor`):
  obtain ⟨t₀, ε_str, ht₀0, ht₀_le, hεstr0, hStrip_avoid⟩ :=
    s32c_seam_radial_strip_avoids_torus G.isOpen_baseOpenDom (G.isOpen_torusOpenDom j₂)
      G.contMDiffOn_baseMap (G.contMDiffOn_torusMap j₂)
      G.bij_fderiv_baseMap (G.bij_fderiv_torusMap j₂)
      (G.torus_subset_dom j₂) (G.injOn_torus j₂) (G.seamParam j₂) (punctureRadius_pos hg_pos)
      hseam_glue' z_s hTmax_pos (fun t ht0 htle v hv => by
        have hst := hStrip_in_A z_s t ht0 htle
        let p_h : StandardHandle := (⟨punctureCenter g j₂ + (punctureRadius g + t) • z_s.1,
          mem_closedBall_zero_iff.mpr hst.1.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩)
        have hp_in : p_h ∈ puncturedDiscBase g hg_pos := fun j₃ => (hst.2 j₃).le
        refine ⟨G.base_subset_dom ⟨p_h, hp_in, rfl⟩, fun hT => ?_⟩
        have hinter : G.baseMap (handleToEuc4 p_h) ∈ G.baseMap '' (handleToEuc4 '' punctureSeam g j₂) := by
          rw [← G.base_inter_torus j₂]; exact ⟨⟨_, ⟨p_h, hp_in, rfl⟩, rfl⟩, hT⟩
        rcases hinter with ⟨_, ⟨p, hpj₂, rfl⟩, hEq⟩
        have hp2_in : p ∈ puncturedDiscBase g hg_pos := s31c_punctureSeam_mem_base hg_pos hpj₂
        have hze := G.injOn_base ⟨p, hp2_in, rfl⟩ ⟨p_h, hp_in, rfl⟩ hEq
        have hu_eq : p.1.1 = p_h.1.1 := by
          have := congrArg euc4FstCLM hze
          simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hpj₂' : ‖(p.1 : Euc 2) - punctureCenter g j₂‖ = punctureRadius g := hpj₂
        rw [hu_eq] at hpj₂'; linarith [hst.2 j₂])
  obtain ⟨r_tor, hrtor0, hrtor_sub, hrtor_inj⟩ := r2b_injOn_open_nhds_of_compact
    (G.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (G.torus_subset_dom j₂)
    (G.contMDiffOn_torusMap j₂) (G.bij_fderiv_torusMap j₂) (G.injOn_torus j₂)
  have hhandle_cont : Continuous handleToEuc4 :=
    euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨r_base, hrbase0, hrbase_sub, hrbase_inj⟩ := r2b_injOn_open_nhds_of_compact
    G.isOpen_baseOpenDom ((isCompact_puncturedDiscBase g hg_pos).image hhandle_cont)
    G.base_subset_dom G.contMDiffOn_baseMap G.bij_fderiv_baseMap G.injOn_base
  -- Open thickening of `modelPuncturedTorus4D` in `G.torusOpenDom j₂` staying in `U_shell ∩ Z_extᶜ`:
  obtain ⟨r_tZ, hrtZ0, hrtZ_sub⟩ := s32c_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    ((G.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (G.isOpen_torusOpenDom j₂)
      (hU_open.inter hZext_cl.isOpen_compl))
    (fun z hz => ⟨G.torus_subset_dom j₂ hz,
      hG_shell (by rw [G.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)),
      Set.disjoint_left.mp hTor_disj_Zext ⟨z, hz, rfl⟩⟩)
  -- Open thickening of radial strip `{u_s + t • z_s | t ∈ [0, t₀]} × ClosedD2` staying in `U_shell ∩ Z_extᶜ`:
  let K_st : Set Euc4 :=
    (fun p : unitInterval × ClosedD2 => euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • z_s.1, p.2.1)) '' Set.univ
  have hKst_cpt : IsCompact K_st :=
    isCompact_univ.image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hKst_sub_base : K_st ⊆ handleToEuc4 '' puncturedDiscBase g hg_pos := by
    rintro _ ⟨⟨s, v⟩, _, rfl⟩
    dsimp only
    by_cases hs0 : (s : ℝ) = 0
    · rw [hs0, zero_mul, zero_smul, add_zero]
      have hz1 := norm_eq_one_of_boundaryS1 z_s
      have hdist : ‖u_s - punctureCenter g j₂‖ = punctureRadius g := by
        dsimp only [u_s]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg_pos).le, hz1, mul_one]
      have hq := punctureBall_norm_lt_quarter hg_pos j₂ hdist.le
      exact ⟨(⟨u_s, mem_closedBall_zero_iff.mpr (by linarith)⟩, v), s31c_punctureSeam_mem_base hg_pos hdist, rfl⟩
    · have hst := hStrip_in_A z_s ((s : ℝ) * t₀) (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) ht₀0)
        (by nlinarith [s.2.2, ht₀_le])
      have hEq : u_s + ((s : ℝ) * t₀) • z_s.1 = punctureCenter g j₂ + (punctureRadius g + (s : ℝ) * t₀) • z_s.1 := by
        dsimp only [u_s]; module
      rw [hEq]
      exact ⟨(⟨_, mem_closedBall_zero_iff.mpr hst.1.le⟩, v), fun j₃ => (hst.2 j₃).le, rfl⟩
  have hKst_sub_open : K_st ⊆ G.baseOpenDom ∩ G.baseMap ⁻¹' (U_shell ∩ Z_extᶜ) := by
    intro z hz
    have hzp := hKst_sub_base hz
    have hyG : G.baseMap z ∈ G.toThickened.thickening := by rw [G.thickening_eq]; exact Or.inl ⟨z, hzp, rfl⟩
    rcases hz with ⟨⟨s, v⟩, _, rfl⟩
    dsimp only at hzp hyG ⊢
    have hlt1 : ‖u_s + ((s : ℝ) * t₀) • z_s.1‖ < 1 := by
      have hz1 := norm_eq_one_of_boundaryS1 z_s
      have hq := punctureBall_norm_lt_quarter hg_pos j₂ (by rw [sub_self, norm_zero]; exact (punctureRadius_pos hg_pos).le)
      have hr16 : punctureRadius g ≤ 1 / 16 := by
        unfold punctureRadius; have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hEq : u_s + ((s : ℝ) * t₀) • z_s.1 = punctureCenter g j₂ + (punctureRadius g + (s : ℝ) * t₀) • z_s.1 := by
        dsimp only [u_s]; module
      rw [hEq]
      have := norm_add_le (punctureCenter g j₂) ((punctureRadius g + (s : ℝ) * t₀) • z_s.1)
      rw [norm_smul, Real.norm_of_nonneg (by nlinarith [punctureRadius_pos hg_pos, s.2.1, ht₀0]), hz1, mul_one] at this
      nlinarith [s.2.2, ht₀_le]
    have hnb : G.baseMap (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • z_s.1, v.1)) ∉
        Set.range (if isB then (S1.T l).stage.toThickened.basisB j else (S1.T l).stage.toThickened.basisA j).map := by
      rintro ⟨a, ha⟩
      have ha_punc : a.1 ∈ puncturedDiscBase g hg_pos := outerAnnulus_subset_puncturedDiscBase g hg_pos
        (by change (1 / 4 : ℝ) ≤ ‖(a.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp a.2]; norm_num)
      have hEq := G.injOn_base ⟨a.1, ha_punc, rfl⟩ hzp (by rw [G.agrees_b a, ha])
      have hu_eq : (a.1.1 : Euc 2) = u_s + ((s : ℝ) * t₀) • z_s.1 := by
        have := congrArg euc4FstCLM hEq; simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have ha1 := mem_sphere_zero_iff_norm.mp a.2; rw [hu_eq] at ha1; linarith
    refine ⟨G.base_subset_dom hzp, hG_shell hyG, ?_⟩
    rintro ((((hKa | hKb) | hMB) | hS1) | hOT)
    · exact Set.disjoint_left.mp hG_open_avoid ⟨hyG, hnb⟩ hKa
    · have hopen := W3.openBody_clear_v6KbB l j
      cases isB
      · exact Set.disjoint_left.mp hopen.1 ⟨by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG, hnb⟩ hKb
      · exact Set.disjoint_left.mp hopen.2 ⟨by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG, hnb⟩ hKb
    · rcases Set.mem_iUnion.mp hMB with ⟨k, hk⟩
      have hclr := W3.toV2.hS2Body_clear_exact k l j
      cases isB
      · exact Set.disjoint_left.mp hclr.1 (by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG) (Or.inr hk)
      · exact Set.disjoint_left.mp hclr.2 (by rw [s31c_grope1_bodyCarrier_eq_thickening]; exact hyG) (Or.inr hk)
    · exact hnb (by rw [← hSeam]; exact ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hOT with ⟨⟨j₃, hj₃⟩, hj₃m⟩
      have hinter : G.baseMap (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • z_s.1, v.1)) ∈
          G.baseMap '' (handleToEuc4 '' punctureSeam g j₃) := by
        rw [← G.base_inter_torus j₃]; exact ⟨⟨_, hzp, rfl⟩, hj₃m⟩
      rcases hinter with ⟨_, ⟨p, hpj₃, rfl⟩, hEq⟩
      have hp_in : p ∈ puncturedDiscBase g hg_pos := s31c_punctureSeam_mem_base hg_pos hpj₃
      have hze := G.injOn_base ⟨p, hp_in, rfl⟩ hzp hEq
      have hu_eq : p.1.1 = u_s + ((s : ℝ) * t₀) • z_s.1 := by
        have := congrArg euc4FstCLM hze; simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hstrict : punctureRadius g < ‖u_s + ((s : ℝ) * t₀) • z_s.1 - punctureCenter g j₃‖ := by
        have hEq2 : u_s + ((s : ℝ) * t₀) • z_s.1 = punctureCenter g j₂ + (punctureRadius g + (s : ℝ) * t₀) • z_s.1 := by
          dsimp only [u_s]; module
        rw [hEq2]
        have hsep := s31c_punctureCenter_sep hg_pos hj₃
        have htri := norm_sub_norm_le (punctureCenter g j₃ - punctureCenter g j₂) ((punctureRadius g + (s : ℝ) * t₀) • z_s.1)
        rw [show (punctureCenter g j₃ - punctureCenter g j₂) - (punctureRadius g + (s : ℝ) * t₀) • z_s.1 =
              punctureCenter g j₃ - (punctureCenter g j₂ + (punctureRadius g + (s : ℝ) * t₀) • z_s.1) by abel,
            norm_sub_rev (punctureCenter g j₃) (punctureCenter g j₂ + (punctureRadius g + (s : ℝ) * t₀) • z_s.1),
            norm_smul, Real.norm_of_nonneg (by nlinarith [punctureRadius_pos hg_pos, s.2.1, ht₀0]),
            norm_eq_one_of_boundaryS1, mul_one] at htri
        nlinarith [punctureRadius_pos hg_pos, s.2.2, ht₀_le]
      have hpj₃' : ‖(p.1 : Euc 2) - punctureCenter g j₃‖ = punctureRadius g := hpj₃
      rw [hu_eq] at hpj₃'; linarith
  obtain ⟨r_st, hrst0, hrst_sub⟩ := hKst_cpt.exists_thickening_subset_open
    (G.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.isOpen_baseOpenDom (hU_open.inter hZext_cl.isOpen_compl))
    hKst_sub_open
  obtain ⟨ε_tay, hεtay0, hTay⟩ := r2b_seam_normal_taylor (u_s := u_s) G.isOpen_baseOpenDom (G.isOpen_torusOpenDom j₂)
    G.contMDiffOn_baseMap (G.contMDiffOn_torusMap j₂)
    G.bij_fderiv_baseMap (G.bij_fderiv_torusMap j₂)
    (G.injOn_base.mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact hKst_sub_base ⟨(0, ⟨v, hv⟩), trivial, by simp⟩))
    (fun v hv => by
      have h := hseam_glue' z_s v hv
      rw [hsp_eq] at h
      exact ⟨h.1, G.torus_subset_dom j₂ ⟨(γ 1, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hγ_mem 1, trivial⟩, rfl⟩, h.2⟩)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : (0 : ℝ) < r_tor / 8))
  -- Pick single tiny `ε_c` satisfying EVERY bound simultaneously:
  let ε_c : ℝ := min (min (min ε_tor ε_nb) (min ε_str (min ε_tay (1 / 8 : ℝ))))
    (min (min (r_tor / 4) (r_tZ / 4)) (min (r_base / 4) (r_st / 4)))
  have hεc0 : 0 < ε_c := lt_min
    (lt_min (lt_min hεt0 hεnb0) (lt_min hεstr0 (lt_min hεtay0 (by norm_num))))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hεc_tor : ε_c ≤ ε_tor := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεc_nb : ε_c ≤ ε_nb := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεc_str : ε_c ≤ ε_str := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεc_tay : ε_c ≤ ε_tay := (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεc_8 : ε_c ≤ 1 / 8 := (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεc_rtor : ε_c < r_tor / 2 := lt_of_le_of_lt (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) (by linarith)
  have hεc_rtZ : ε_c < r_tZ / 2 := lt_of_le_of_lt (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) (by linarith)
  have hεc_rbase : 3 * ε_c < r_base := by
    have : ε_c ≤ r_base / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hεc_rst : 3 * ε_c < r_st := by
    have : ε_c ≤ r_st / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  -- Step 4: Chain base slide at `u₀ := u_s + t₀ • z_s.1` with radius `ε_c`:
  let u₀ : Euc 2 := u_s + t₀ • z_s.1
  have hu₀_in := hStrip_in_A z_s t₀ ht₀0 ht₀_le
  have hu₀_eq : u₀ = punctureCenter g j₂ + (punctureRadius g + t₀) • z_s.1 := by dsimp only [u₀, u_s]; module
  have hStrip_pt : ∀ (s_t : unitInterval) (r_v : ℝ), 1 < r_v → r_v ≤ 1 + ε_c → ∀ w : BoundaryS1,
      euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1) ∈ G.baseOpenDom ∧
      G.baseMap (euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1)) ∉
        K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
          (S1.T l).stage.toThickened.thickening ∧
      G.baseMap (euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1)) ∈ U_shell := by
    intro s_t r_v hrv1 hrv_le w
    have hwn := norm_eq_one_of_boundaryS1 w
    have hdist : dist (euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1))
        (euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, w.1)) = r_v - 1 := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1) -
          euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, w.1) = euc2ProdToEuc4 (0, (r_v - 1) • w.1) := by
        ext i; fin_cases i <;> (simp [euc2ProdToEuc4]; try ring)
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (0, (r_v - 1) • w.1)‖ ^ 2 = ‖(r_v - 1) • w.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]
      have hrn : ‖(r_v - 1) • w.1‖ = r_v - 1 := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, (r_v - 1) • w.1)), norm_nonneg ((r_v - 1) • w.1)]
    have hth_st : euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1) ∈ Metric.thickening r_st K_st :=
      Metric.mem_thickening_iff.mpr ⟨_, ⟨(s_t, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), trivial, rfl⟩,
        by rw [hdist]; linarith⟩
    have hU := hrst_sub hth_st
    have hth_base : euc2ProdToEuc4 (u_s + ((s_t : ℝ) * t₀) • z_s.1, r_v • w.1) ∈
        Metric.thickening r_base (handleToEuc4 '' puncturedDiscBase g hg_pos) :=
      Metric.mem_thickening_iff.mpr ⟨_, hKst_sub_base ⟨(s_t, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), trivial, rfl⟩,
        by rw [hdist]; linarith⟩
    have hnot_tor := (hStrip_avoid ((s_t : ℝ) * t₀) (mul_nonneg s_t.2.1 ht₀0.le) (by nlinarith [s_t.2.2])
      (r_v - 1) (by linarith) (by linarith) w).2
    rw [show 1 + (r_v - 1) = r_v by ring] at hnot_tor
    refine ⟨hU.1, ?_, hU.2.1⟩
    rintro ((((hKa | hKb) | hMB) | hGm) | hS1)
    · exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inl hKa))))
    · exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inr hKb))))
    · exact hU.2.2 (Or.inl (Or.inl (Or.inr hMB)))
    · rw [G.thickening_eq] at hGm
      rcases hGm with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hTor
      · have hze := hrbase_inj (Metric.self_subset_thickening hrbase0 _ ⟨p, hp, rfl⟩) hth_base hEq
        have hv_eq : (p.2 : Euc 2) = r_v • w.1 := by
          have := congrArg euc4SndCLM hze; simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hvn : ‖r_v • w.1‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]
        linarith [mem_closedBall_zero_iff.mp p.2.2, hv_eq ▸ hvn]
      · rcases Set.mem_iUnion.mp hTor with ⟨j₃, hj₃⟩
        by_cases hj : j₃ = j₂
        · subst hj; exact hnot_tor hj₃
        · exact hU.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j₃, hj⟩, hj₃⟩))
    · exact hU.2.2 (Or.inl (Or.inr hS1))
  obtain ⟨C_base, hCb_c, hCb_b, hCb_d, hCb_s, hCb_v⟩ :=
    s31c_stage2_base_slide_corridor_cap_sq Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
      S2_r1 W3 S' l j isB hK_cl hU_open hSph_avoid hSph_shell hS1_shell hG_shell hG_open_avoid
      hBase_avoid_noOwn hTor_avoid (hu₀_eq ▸ hu₀_in.1) (fun j₃ => hu₀_eq ▸ hu₀_in.2 j₃) hεc0
      (fun s hs1 hsle w => by
        have h := hStrip_pt 1 s hs1 hsle w
        simpa [u₀] using h) sgn
  -- Step 5: Build the 4-stage `K_bB ∪ K_MB`-free torus-to-base collar homotopy `H_tot`:
  let w_sgn : BoundaryS1 → BoundaryS1 := fun z => if sgn then z else r2bReflS1 z
  have hwsgn_cont : Continuous w_sgn := by cases sgn; exact r2bReflS1_continuous; exact continuous_id
  -- (a) Torus radial ramp `1 + ε_tor → 1 + ε_c` at `(θ₀, φ₀)`:
  let radT : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * (1 + ε_tor) + (s : ℝ) * (1 + ε_c)
  have hradT_b : ∀ s : unitInterval, 1 < radT s ∧ radT s ≤ 1 + ε_tor := fun s => by
    dsimp only [radT]; constructor <;> nlinarith [s.2.1, s.2.2]
  have hradT_c : Continuous radT :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  let H_1 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (radT p.1 • (w_sgn p.2).1)),
     (G.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const.prodMk continuous_const).prodMk
           ((hradT_c.comp continuous_fst).smul (continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd)))))
       fun p => (hRad_tor (radT p.1) (hradT_b p.1).1 (hradT_b p.1).2 (w_sgn p.2)).1⟩
  -- (b) Torus path slide along `γ` at radius `1 + ε_c`:
  have hγ_pt : ∀ (s : unitInterval) (w : BoundaryS1),
      torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε_c) • w.1) ∈ G.torusOpenDom j₂ ∧
      G.torusMap j₂ (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε_c) • w.1)) ∉
        K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
          (S1.T l).stage.toThickened.thickening ∧
      G.torusMap j₂ (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε_c) • w.1)) ∈ U_shell := by
    intro s w
    have hwn := norm_eq_one_of_boundaryS1 w
    have hd : dist (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε_c) • w.1))
        (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ≤ (1 / 2 : ℝ) * ε_c := by
      rw [dist_eq_norm]
      have h1 := s31c_norm_torusThickMap_sub_v_c3 (γ s).1 (γ s).2 ((1 + ε_c) • w.1) w.1
      have hvd : ‖(1 + ε_c) • w.1 - w.1‖ = ε_c := by
        rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεc0.le, hwn, mul_one]
      linarith
    have hmem0 : torusThickMap (γ s).1.1 (γ s).2.1 w.1 ∈ modelPuncturedTorus4D :=
      ⟨(γ s, ⟨w.1, mem_closedBall_zero_iff.mpr hwn.le⟩), ⟨hγ_mem s, trivial⟩, rfl⟩
    have hU := hrtZ_sub (Metric.mem_thickening_iff.mpr ⟨_, hmem0, by linarith⟩)
    have hth_tor : torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε_c) • w.1) ∈
        Metric.thickening r_tor modelPuncturedTorus4D :=
      Metric.mem_thickening_iff.mpr ⟨_, hmem0, by linarith⟩
    have hnot_base := (hnb (γ s) (hγ_mem s) w ε_c hεc0 hεc_nb).2
    rw [hAfull_eq] at hnot_base
    refine ⟨hU.1, ?_, hU.2.1⟩
    rintro ((((hKa | hKb) | hMB) | hGm) | hS1)
    · exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inl hKa))))
    · exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inr hKb))))
    · exact hU.2.2 (Or.inl (Or.inl (Or.inr hMB)))
    · rw [G.thickening_eq] at hGm
      rcases hGm with hB | hTor
      · exact hnot_base hB
      · rcases Set.mem_iUnion.mp hTor with ⟨j₃, hj₃⟩
        by_cases hj : j₃ = j₂
        · subst hj
          rcases hj₃ with ⟨z₀, hz₀, hEq⟩
          have hze := hrtor_inj (Metric.self_subset_thickening hrtor0 _ hz₀) hth_tor hEq
          rcases hz₀ with ⟨⟨q₀, v₀⟩, ⟨_, _⟩, rfl⟩
          have hv₀b : ∀ i : Fin 2, |v₀.1 i| ≤ 1 := fun i =>
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀.1 i).trans (mem_closedBall_zero_iff.mp v₀.2)
          have h1 := (r2bTorusUnpack_torusThickMap (θ := q₀.1) (φ := q₀.2) (v := v₀.1)
            (by linarith [(abs_le.mp (hv₀b 0)).1]) (by linarith [(abs_le.mp (hv₀b 1)).1])).2.1
          have hwb : ∀ i : Fin 2, |((1 + ε_c) • w.1) i| ≤ 1 + ε_c := fun i =>
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + ε_c) • w.1) i).trans_eq
              (by rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one])
          have h2 := (r2bTorusUnpack_torusThickMap (θ := (γ s).1) (φ := (γ s).2) (v := (1 + ε_c) • w.1)
            (by linarith [(abs_le.mp (hwb 0)).1]) (by linarith [(abs_le.mp (hwb 1)).1])).2.1
          have hv_eq := congrArg r2bTorusUnpackV hze
          rw [h1, h2] at hv_eq
          have hvn : ‖(1 + ε_c) • w.1‖ = 1 + ε_c := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), hwn, mul_one]
          linarith [mem_closedBall_zero_iff.mp v₀.2, hv_eq ▸ hvn]
        · exact hU.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j₃, hj⟩, hj₃⟩))
    · exact hU.2.2 (Or.inl (Or.inr hS1))
  let H_2 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G.torusMap j₂ (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε_c) • (w_sgn p.2).1)),
     (G.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd)).const_smul (1 + ε_c))))
       fun p => (hγ_pt p.1 (w_sgn p.2)).1⟩
  -- (c) Seam normal Taylor homotopy `H_3` from `G.torusMap j₂ (γ 1, (1 + ε_c) • w_sgn)` to `G.baseMap (u_s, (1 + ε_c) • w_sgn)`:
  obtain ⟨H_tay, hHtay_0, hHtay_1, hHtay_pts⟩ := hTay ε_c hεc0 hεc_tay
  let H_3 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => H_tay (p.1, w_sgn p.2), H_tay.continuous.comp (continuous_fst.prodMk (hwsgn_cont.comp continuous_snd))⟩
  have hH3_props : ∀ (t : unitInterval) (z : BoundaryS1),
      H_3 (t, z) ∉ K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
        (S1.T l).stage.toThickened.thickening ∧ H_3 (t, z) ∈ U_shell := by
    intro t z
    obtain ⟨⟨u', v', _, hEqF, hu'd, hv'lo, hv'hi⟩, ⟨zG, _, hzG_dom, hEqG, hzGv_lo, hzGv_hi, hθd, hφd⟩⟩ :=
      hHtay_pts t (w_sgn z)
    let v'u : Euc 2 := (‖v'‖)⁻¹ • v'
    have hv'u_n : ‖v'u‖ = 1 := by
      dsimp only [v'u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]
    have hdistF : dist (euc2ProdToEuc4 (u', v')) (euc2ProdToEuc4 (u_s, v'u)) < 3 * ε_c := by
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u', v') - euc2ProdToEuc4 (u_s, v'u) =
          euc2ProdToEuc4 (u' - u_s, v' - v'u) := by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u' - u_s, v' - v'u)‖ ^ 2 = ‖u' - u_s‖ ^ 2 + ‖v' - v'u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]; ring
      have hvd : ‖v' - v'u‖ = ‖v'‖ - 1 := by
        have heq : v' - v'u = ((‖v'‖ - 1) * ‖v'‖⁻¹) • v' := by
          dsimp only [v'u]; rw [sub_mul, one_mul, mul_inv_cancel₀ (by linarith), sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))),
          mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
      have hle : ‖euc2ProdToEuc4 (u' - u_s, v' - v'u)‖ ≤ ‖u' - u_s‖ + ‖v' - v'u‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u' - u_s, v' - v'u)), norm_nonneg (u' - u_s), norm_nonneg (v' - v'u)]
      linarith
    have hth_st : euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_st K_st :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, v'u),
        ⟨(0, ⟨v'u, mem_closedBall_zero_iff.mpr hv'u_n.le⟩), trivial, by simp⟩, lt_trans hdistF hεc_rst⟩
    have hU := hrst_sub hth_st
    have hth_base : euc2ProdToEuc4 (u', v') ∈ Metric.thickening r_base (handleToEuc4 '' puncturedDiscBase g hg_pos) :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_s, v'u),
        hKst_sub_base ⟨(0, ⟨v'u, mem_closedBall_zero_iff.mpr hv'u_n.le⟩), trivial, by simp⟩, lt_trans hdistF hεc_rbase⟩
    refine ⟨?_, by change H_tay (t, w_sgn z) ∈ U_shell; rw [hEqF]; exact hU.2.1⟩
    change H_tay (t, w_sgn z) ∉ _
    rintro ((((hKa | hKb) | hMB) | hGm) | hS1)
    · rw [hEqF] at hKa; exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inl hKa))))
    · rw [hEqF] at hKb; exact hU.2.2 (Or.inl (Or.inl (Or.inl (Or.inr hKb))))
    · rw [hEqF] at hMB; exact hU.2.2 (Or.inl (Or.inl (Or.inr hMB)))
    · rw [G.thickening_eq] at hGm
      rcases hGm with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hTor
      · rw [hEqF] at hEq
        have hze := hrbase_inj (Metric.self_subset_thickening hrbase0 _ ⟨p, hp, rfl⟩) hth_base hEq
        have hv_eq : (p.2 : Euc 2) = v' := by
          have := congrArg euc4SndCLM hze; simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        linarith [mem_closedBall_zero_iff.mp p.2.2, hv_eq ▸ hv'lo]
      · rcases Set.mem_iUnion.mp hTor with ⟨j₃, hj₃⟩
        by_cases hj : j₃ = j₂
        · subst hj
          rcases hj₃ with ⟨z₀, hz₀, hEq⟩
          rw [hEqG] at hEq
          -- Bound `dist zG (torusThickMap (γ 1).1 (γ 1).2 vGu) < r_tor` so `hrtor_inj` yields `z₀ = zG`!
          let vG : Euc 2 := r2bTorusUnpackV zG
          let vGu : Euc 2 := (‖vG‖)⁻¹ • vG
          have hvGu_n : ‖vGu‖ = 1 := by
            dsimp only [vGu]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
              inv_mul_cancel₀ (by linarith)]
          have hzG_rec : zG = torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vG :=
            (r2bTorusUnpack_reconstruct hzG_dom).symm
          have hθG_n : ‖r2bTorusUnpackTheta zG‖ = 1 := by
            dsimp only [r2bTorusUnpackTheta]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzG_dom.1)]
          have hφG_n : ‖r2bTorusUnpackPhi zG‖ = 1 := by
            dsimp only [r2bTorusUnpackPhi]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzG_dom.2)]
          have hdistG : dist zG (torusThickMap (γ 1).1.1 (γ 1).2.1 vGu) < r_tor := by
            rw [hzG_rec]
            let zMid := torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vGu
            have hd1 : dist (torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vG) zMid ≤ ε_c := by
              rw [dist_eq_norm]
              have h1 := s31c_norm_torusThickMap_sub_v_c3
                ⟨r2bTorusUnpackTheta zG, mem_sphere_zero_iff_norm.mpr hθG_n⟩
                ⟨r2bTorusUnpackPhi zG, mem_sphere_zero_iff_norm.mpr hφG_n⟩ vG vGu
              have hvd : ‖vG - vGu‖ = ‖vG‖ - 1 := by
                have heq : vG - vGu = ((‖vG‖ - 1) * ‖vG‖⁻¹) • vG := by
                  dsimp only [vGu]; rw [sub_mul, one_mul, mul_inv_cancel₀ (by linarith), sub_smul, one_smul]
                rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))),
                  mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
              linarith
            have hd2 : dist zMid (torusThickMap (γ 1).1.1 (γ 1).2.1 vGu) < r_tor / 2 := by
              rw [dist_eq_norm]
              have hvGu_b : ∀ i : Fin 2, |vGu i| ≤ 1 := fun i =>
                (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vGu i).trans_eq hvGu_n
              have hsub : zMid - torusThickMap (γ 1).1.1 (γ 1).2.1 vGu =
                  euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * vGu 0) • (r2bTorusUnpackTheta zG - (γ 1).1.1),
                    (1 + (1 / 4 : ℝ) * vGu 1) • (r2bTorusUnpackPhi zG - (γ 1).2.1)) := by
                ext i; fin_cases i <;> simp [zMid, torusThickMap, euc2ProdToEuc4] <;> ring
              rw [hsub]
              have hsq : ‖euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * vGu 0) • (r2bTorusUnpackTheta zG - (γ 1).1.1),
                    (1 + (1 / 4 : ℝ) * vGu 1) • (r2bTorusUnpackPhi zG - (γ 1).2.1))‖ ^ 2 =
                  ‖(1 + (1 / 4 : ℝ) * vGu 0) • (r2bTorusUnpackTheta zG - (γ 1).1.1)‖ ^ 2 +
                  ‖(1 + (1 / 4 : ℝ) * vGu 1) • (r2bTorusUnpackPhi zG - (γ 1).2.1)‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                  Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]; simp [euc2ProdToEuc4]; ring
              have hn0 : ‖(1 + (1 / 4 : ℝ) * vGu 0) • (r2bTorusUnpackTheta zG - (γ 1).1.1)‖ < (5 / 4 : ℝ) * (r_tor / 8) := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp (hvGu_b 0)).1]), ← dist_eq_norm]
                have hθr : dist (r2bTorusUnpackTheta zG) (γ 1).1.1 < r_tor / 8 :=
                  lt_of_lt_of_le hθd (min_le_right _ _)
                nlinarith [(abs_le.mp (hvGu_b 0)).2, dist_nonneg (x := r2bTorusUnpackTheta zG) (y := (γ 1).1.1)]
              have hn1 : ‖(1 + (1 / 4 : ℝ) * vGu 1) • (r2bTorusUnpackPhi zG - (γ 1).2.1)‖ < (5 / 4 : ℝ) * (r_tor / 8) := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp (hvGu_b 1)).1]), ← dist_eq_norm]
                have hφr : dist (r2bTorusUnpackPhi zG) (γ 1).2.1 < r_tor / 8 :=
                  lt_of_lt_of_le hφd (min_le_right _ _)
                nlinarith [(abs_le.mp (hvGu_b 1)).2, dist_nonneg (x := r2bTorusUnpackPhi zG) (y := (γ 1).2.1)]
              nlinarith [norm_nonneg (euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * vGu 0) • (r2bTorusUnpackTheta zG - (γ 1).1.1),
                  (1 + (1 / 4 : ℝ) * vGu 1) • (r2bTorusUnpackPhi zG - (γ 1).2.1))),
                norm_nonneg ((1 + (1 / 4 : ℝ) * vGu 0) • (r2bTorusUnpackTheta zG - (γ 1).1.1)),
                norm_nonneg ((1 + (1 / 4 : ℝ) * vGu 1) • (r2bTorusUnpackPhi zG - (γ 1).2.1))]
            calc dist (torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vG)
                    (torusThickMap (γ 1).1.1 (γ 1).2.1 vGu)
                ≤ dist (torusThickMap (r2bTorusUnpackTheta zG) (r2bTorusUnpackPhi zG) vG) zMid +
                    dist zMid (torusThickMap (γ 1).1.1 (γ 1).2.1 vGu) := dist_triangle _ _ _
              _ < r_tor := by linarith
          have hth_zG : zG ∈ Metric.thickening r_tor modelPuncturedTorus4D :=
            Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ 1).1.1 (γ 1).2.1 vGu,
              ⟨(γ 1, ⟨vGu, mem_closedBall_zero_iff.mpr hvGu_n.le⟩), ⟨hγ_mem 1, trivial⟩, rfl⟩, hdistG⟩
          have hze := hrtor_inj (Metric.self_subset_thickening hrtor0 _ hz₀) hth_zG hEq
          rcases hz₀ with ⟨⟨q₀, v₀⟩, ⟨_, _⟩, rfl⟩
          have hv₀b : ∀ i : Fin 2, |v₀.1 i| ≤ 1 := fun i =>
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀.1 i).trans (mem_closedBall_zero_iff.mp v₀.2)
          have h1 := (r2bTorusUnpack_torusThickMap (θ := q₀.1) (φ := q₀.2) (v := v₀.1)
            (by linarith [(abs_le.mp (hv₀b 0)).1]) (by linarith [(abs_le.mp (hv₀b 1)).1])).2.1
          have hv_eq := congrArg r2bTorusUnpackV hze
          rw [h1] at hv_eq
          linarith [mem_closedBall_zero_iff.mp v₀.2, hv_eq ▸ hzGv_lo]
        · rw [hEqF] at hj₃; exact hU.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j₃, hj⟩, hj₃⟩))
    · rw [hEqF] at hS1; exact hU.2.2 (Or.inl (Or.inr hS1))
  -- (d) Radial strip slide `H_4` along `u_s + (s * t₀) • z_s.1` at radius `1 + ε_c`:
  let H_4 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G.baseMap (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • z_s.1, (1 + ε_c) • (w_sgn p.2).1)),
     G.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
           ((continuous_subtype_val.comp (hwsgn_cont.comp continuous_snd)).const_smul (1 + ε_c))))
       fun p => (hStrip_pt p.1 (1 + ε_c) (by linarith) le_rfl (w_sgn p.2)).1⟩
  obtain ⟨H_12, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H_1 H_2 (fun z => by
    change G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (radT 1 • (w_sgn z).1)) =
      G.torusMap j₂ (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε_c) • (w_sgn z).1))
    rw [hγ0]; simp [radT])
  obtain ⟨H_123, hH123_0, hH123_1, hH123_sub⟩ := r2b_homotopy_trans H_12 H_3 (fun z => by
    rw [hH12_1 z]; exact (hHtay_0 (w_sgn z)).symm)
  obtain ⟨H_tot, hHtot_0, hHtot_1, hHtot_sub⟩ := r2b_homotopy_trans H_123 H_4 (fun z => by
    rw [hH123_1 z]
    change H_tay (1, w_sgn z) = G.baseMap (euc2ProdToEuc4 (u_s + ((0 : ℝ) * t₀) • z_s.1, (1 + ε_c) • (w_sgn z).1))
    rw [hHtay_1 (w_sgn z)]; simp)
  have hHtot_props : ∀ y ∈ Set.range H_tot,
      y ∉ K_avoid ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ G.toThickened.thickening ∪
        (S1.T l).stage.toThickened.thickening ∧ y ∈ U_shell := by
    intro y hy
    rcases hHtot_sub hy with h123 | ⟨p, rfl⟩
    · rcases hH123_sub h123 with h12 | ⟨p, rfl⟩
      · rcases hH12_sub h12 with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact (hRad_tor (radT p.1) (hradT_b p.1).1 (hradT_b p.1).2 (w_sgn p.2)).2
        · exact (hγ_pt p.1 (w_sgn p.2)).2
      · exact hH3_props p.1 p.2
    · exact (hStrip_pt p.1 (1 + ε_c) (by linarith) le_rfl (w_sgn p.2)).2
  -- Glue `H_tot` onto `C_base` via `s31c_corridor_sq_collar_glue` with `sgn := true, θ_rot := 0`:
  let F_in : Euc 2 → M := fun v => G.baseMap (euc2ProdToEuc4 (u₀, (1 + ε_c) • (if sgn then v else
    WithLp.toLp 2 ![v 0, -(v 1)])))
  let F_out : Euc 2 → M := fun u => G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1
    ((1 + ε_tor) • (w_sgn (r2bProjS1 u)).1))
  obtain ⟨C_sq, hCsq_c, hCsq_b, hCsq_sub, hCsq_v⟩ :=
    s31c_corridor_sq_collar_glue (C_anc := C_base) (F_in := F_in) (F_out := F_out) (θ_rot := 0) true
      hCb_c
      (fun u hu => by
        rw [hCb_b u hu, rotAngle2D_zero]
        dsimp only [F_in]; cases sgn <;> rfl)
      hCb_v H_tot
      (fun z => by
        rw [hHtot_0 z, hH123_0 z, hH12_0 z]
        change G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 (radT 0 • (w_sgn z).1)) =
          G.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + ε_tor) • (w_sgn (r2bProjS1 (s31cSqOfS1 z))).1))
        have hrad0 : radT 0 = 1 + ε_tor := by simp [radT]
        have hproj : r2bProjS1 (s31cSqOfS1 z) = z := by
          have hz_ne : z.1 ≠ 0 := by intro h0; have := norm_eq_one_of_boundaryS1 z; rw [h0, norm_zero] at this; norm_num at this
          have hpos : 0 < (max |z.1 0| |z.1 1|)⁻¹ := inv_pos.mpr (s31cSqOfS1_max_pos z)
          change r2bProjS1 ((max |z.1 0| |z.1 1|)⁻¹ • z.1) = z
          rw [s31c_r2bProjS1_pos_smul hpos hz_ne]
          apply Subtype.ext
          simp only [r2bProjS1, dite_eq_right hz_ne, norm_eq_one_of_boundaryS1, inv_one, one_smul]
        rw [hrad0, hproj])
      (fun z => by
        rw [hHtot_1 z]
        simp only [↓reduceIte, rotAngle2D_zero]
        change G.baseMap (euc2ProdToEuc4 (u_s + ((1 : ℝ) * t₀) • z_s.1, (1 + ε_c) • (w_sgn z).1)) = F_in z.1
        rw [one_mul]; dsimp only [F_in, u₀, w_sgn]; cases sgn <;> rfl)
      (by
        rw [Set.disjoint_left]; intro y hy hBad
        have hp := (hHtot_props y hy).1
        rcases hBad with hKb | hMB
        · exact hp (Or.inl (Or.inl (Or.inl (Or.inr hKb))))
        · exact hp (Or.inl (Or.inl (Or.inr hMB))))
  refine ⟨C_sq, hCsq_c, hCsq_b, ?_, ?_, hCsq_v⟩
  · rw [Set.disjoint_left]; intro y hy hBad
    rcases hCsq_sub hy with hH | hC
    · have hp := (hHtot_props y hH).1
      rcases hBad with (hKa | hG) | hS1
      · exact hp (Or.inl (Or.inl (Or.inl (Or.inl hKa))))
      · exact hp (Or.inl (Or.inr hG))
      · exact hp (Or.inr hS1)
    · exact Set.disjoint_left.mp hCb_d hC hBad
  · intro y hy
    rcases hCsq_sub hy with hH | hC
    · exact (hHtot_props y hH).2
    · exact hCb_s hC

end Stage2SlideCorridorCaps

#print axioms s31c_stage1_str_negOrtho_cap_nobB
#print axioms s31c_stage2_anchor_corridor_cap_sq
#print axioms s31c_corridor_sq_collar_glue
#print axioms s31c_stage2_base_slide_corridor_cap_sq
#print axioms s31c_stage2_torus_slide_corridor_cap_sq

end Poincare4DModern.Core
