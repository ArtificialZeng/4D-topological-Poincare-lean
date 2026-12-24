import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05A_Stage2AnchorCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_05B: Unconditional Stage-2 `GA` (`b_B`-Free) & `GB` (Vertical-Corridor) Anchor Caps
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05B_Stage2GAGBAnchorCaps4D`)

Closes the Stage-2 attaching-seam commutator anchor caps for **BOTH** `GA` and `GB` under `V0_03B` V3
(`V0Stage1ExtClear` + `V0Round1WitnessV3Gen` + `SwarmOblig2BStage1KindClear` + `hCorner_pw` +
`capBdyClear` `S'`):

1. **`bdyV2_stage2_GA_anchor_cap_nobB`**:
   For every Stage-2 `GA l j'` (at `r2bNegOrthoS1 = (0, -1)`), yields `t_anc ∈ (0, 1/4)` and `r_max > 0`
   such that for **every** `r₀ ∈ (0, r_max]`, there is a **100% `v6StepDKbB Qv`-FREE** continuous disk
   `D_GA : C(ClosedD2, M)` capping `(GA l j').stage.baseMap ((1 - t_anc) • r2bNegOrthoS1, (1 + r₀) • z)`
   and avoiding `K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2` inside `U_shell`.
2. **`bdyV2_stage2_GB_anchor_corridor_data`**:
   For every Stage-2 `GB l j'` (at `s32cOrthoS1 = (0, +1)`), yields `t_anc ∈ (0, 1/4)` and `r_max > 0`
   such that for **every** `r₀ ∈ (0, r_max]`, there exist `H_seam_rad : C(unitInterval × BoundaryS1, M)`,
   `D_outer : C(ClosedD2, M)`, `θ₀ : ℝ`, `δ_arc > 0` with:
   - `H_seam_rad (0, z) = (GB l j').stage.baseMap ((1 - t_anc) • s32cOrthoS1, (1 + r₀) • z)`,
   - `H_seam_rad (1, z) = D_outer (boundaryS1ToD2 z)`,
   - `Set.range H_seam_rad ∪ Set.range D_outer` inside `U_shell` and disjoint from
     `K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2`,
   - `Disjoint (Set.range H_seam_rad) (v6StepDKMB Qv W3.toV2.M_B)`,
   - `Disjoint (Set.range D_outer) (v6StepDKbB Qv)`,
   - `∀ θ, |θ - θ₀| ≤ δ_arc → ∀ s, H_seam_rad (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv`.

Prepending any Stage-2 base- or torus-slide homotopy (`BdyV2_05C`) immediately yields a full
vertical-corridor square cap for every Stage-2 hit!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

/-! ## Section 1: Closedness, Compactness & Homotopy-to-Disk Gluing Helpers -/

section GlueAndClosedHelpers

variable {M : Type} [MetricSpace M]

/-- Glue a boundary homotopy `H : C(unitInterval × BoundaryS1, M)` (from `H (0, z)` at `‖x‖ = 1`
to `H (1, z) = D z` at `‖x‖ = 1/2`) onto `D : C(ClosedD2, M)` (on `‖x‖ ≤ 1/2`). -/
def bdyV2GlueHomotopyToDisk
    (H : C(unitInterval × BoundaryS1, M)) (D : C(ClosedD2, M))
    (hEnd : ∀ z : BoundaryS1, H (1, z) = D (boundaryS1ToD2 z)) : C(ClosedD2, M) :=
  let sOf : ClosedD2 → unitInterval := fun x =>
    ⟨max 0 (min 1 (2 - 2 * ‖(x : Euc 2)‖)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let uIn : ClosedD2 → ClosedD2 := fun x =>
    ⟨if ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • x.1 else 0, by
      rw [mem_closedBall_zero_iff]; split_ifs with h
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      · rw [norm_zero]; norm_num⟩
  let f : ClosedD2 → M := fun x =>
    if ‖(x : Euc 2)‖ ≤ 1 / 2 then D (uIn x) else H (sOf x, r2bProjS1 x.1)
  ⟨f, continuous_iff_continuousAt.mpr fun x => by
    have hs_c : Continuous sOf :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul (continuous_subtype_val.norm))))) _
    have hf1_at : ∀ y : ClosedD2, ‖(y : Euc 2)‖ ≤ 1 / 2 →
        ContinuousAt (fun z : ClosedD2 =>
          D ⟨(min 1 (2 * ‖(z : Euc 2)‖) / max (1 / 4) ‖(z : Euc 2)‖) • z.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
              (div_nonneg (le_min zero_le_one (by positivity)) (le_trans (by norm_num) (le_max_left _ _)))]
            by_cases h4 : ‖(z : Euc 2)‖ ≤ 1 / 4
            · rw [max_eq_left h4, div_mul_eq_mul_div, div_le_one (by norm_num)]
              have hm : min 1 (2 * ‖(z : Euc 2)‖) ≤ 1 := min_le_left _ _
              nlinarith [norm_nonneg (z : Euc 2)]
            · push Not at h4
              rw [max_eq_right h4.le, div_mul_cancel₀ _ (by linarith)]
              exact min_le_left _ _⟩) y := fun y _ => by
      refine (D.continuous.comp (Continuous.subtype_mk ?_ _)).continuousAt
      refine ((continuous_const.min (continuous_const.mul continuous_subtype_val.norm)).div
        (continuous_const.max continuous_subtype_val.norm) fun z =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (le_max_left _ _)).ne').smul
        continuous_subtype_val
    have hnorm_c : Continuous (fun z : ClosedD2 => ‖(z : Euc 2)‖) := continuous_subtype_val.norm
    have hD2_cont : ∀ y : ClosedD2, ‖(y : Euc 2)‖ < 1 / 2 → ContinuousAt f y := fun y hy => by
      have hsub : Continuous (fun z : ClosedD2 =>
          D ⟨if ‖(z : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • z.1 else ‖(z : Euc 2)‖⁻¹ • z.1, by
            rw [mem_closedBall_zero_iff]; split_ifs with h
            · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ (by linarith)]⟩) := by
        refine D.continuous.comp (Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z => ?_) _)
        rw [Metric.continuousAt_iff]; intro ε hε
        have hn_pos : ∀ w : ClosedD2, (1 / 4 : ℝ) < ‖(w : Euc 2)‖ →
            ContinuousAt (fun q : ClosedD2 => ‖(q : Euc 2)‖⁻¹ • (q : Euc 2)) w := fun w hw =>
          (hnorm_c.continuousAt.inv₀ (by linarith)).smul continuous_subtype_val.continuousAt
        by_cases hlt : ‖(z : Euc 2)‖ < 1 / 2
        · obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.mp (isOpen_lt hnorm_c continuous_const) z hlt
          obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp
            (continuous_subtype_val.const_smul (2 : ℝ) : Continuous fun q : ClosedD2 => (2 : ℝ) • q.1).continuousAt ε hε
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
          have hql : ‖(q : Euc 2)‖ < 1 / 2 := h1 (lt_of_lt_of_le hq (min_le_left _ _))
          simp only [hlt.le, hql.le, ↓reduceIte]
          exact h2 (lt_of_lt_of_le hq (min_le_right _ _))
        · by_cases hgt : (1 / 2 : ℝ) < ‖(z : Euc 2)‖
          · obtain ⟨δ₁, hδ₁, h1⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hnorm_c) z hgt
            obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (hn_pos z (by linarith)) ε hε
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
            have hqg : (1 / 2 : ℝ) < ‖(q : Euc 2)‖ := h1 (lt_of_lt_of_le hq (min_le_left _ _))
            simp only [not_le.mpr hgt, not_le.mpr hqg, ↓reduceIte]
            exact h2 (lt_of_lt_of_le hq (min_le_right _ _))
          · have heq : ‖(z : Euc 2)‖ = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp
              (continuous_subtype_val.const_smul (2 : ℝ) : Continuous fun q : ClosedD2 => (2 : ℝ) • q.1).continuousAt ε hε
            obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (hn_pos z (by linarith)) ε hε
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
            simp only [heq, le_refl, ↓reduceIte]
            split_ifs with hql
            · exact h1 (lt_of_lt_of_le hq (min_le_left _ _))
            · have hze : (2 : ℝ) • z.1 = ‖(z : Euc 2)‖⁻¹ • z.1 := by rw [heq]; norm_num
              rw [hze]; exact h2 (lt_of_lt_of_le hq (min_le_right _ _))
      have hev : f =ᶠ[𝓝 y] fun z : ClosedD2 =>
          D ⟨if ‖(z : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • z.1 else ‖(z : Euc 2)‖⁻¹ • z.1, by
            rw [mem_closedBall_zero_iff]; split_ifs with h
            · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
            · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ (by linarith)]⟩ := by
        filter_upwards [(isOpen_lt hnorm_c continuous_const).mem_nhds hy] with z hz
        dsimp only [f, uIn]; simp only [hz.le, ↓reduceIte]
      exact hsub.continuousAt.congr hev.symm
    have hf2_at : ∀ y : ClosedD2, (1 / 4 : ℝ) < ‖(y : Euc 2)‖ →
        ContinuousAt (fun z : ClosedD2 => H (sOf z, r2bProjS1 z.1)) y := fun y hy => by
      have hp : ContinuousAt (fun z : ClosedD2 => r2bProjS1 z.1) y :=
        (r2bProjS1_continuousOn_ne_zero.continuousAt
          (isOpen_ne.mem_nhds (norm_pos_iff.mp (by linarith)))).comp continuous_subtype_val.continuousAt
      exact H.continuous.continuousAt.comp (hs_c.continuousAt.prodMk hp)
    by_cases hlt : ‖(x : Euc 2)‖ < 1 / 2
    · exact hD2_cont x hlt
    · by_cases hgt : (1 / 2 : ℝ) < ‖(x : Euc 2)‖
      · refine (hf2_at x (by linarith)).congr ?_
        filter_upwards [(isOpen_lt continuous_const hnorm_c).mem_nhds hgt] with z hz
        dsimp only [f]; simp only [not_le.mpr hz, ↓reduceIte]
      · have heq : ‖(x : Euc 2)‖ = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        rw [Metric.continuousAt_iff]; intro ε hε
        let g1 : ClosedD2 → M := fun z =>
          D ⟨(min 1 (2 * ‖(z : Euc 2)‖) / max (1 / 4) ‖(z : Euc 2)‖) • z.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
              (div_nonneg (le_min zero_le_one (by positivity)) (le_trans (by norm_num) (le_max_left _ _)))]
            by_cases h4 : ‖(z : Euc 2)‖ ≤ 1 / 4
            · rw [max_eq_left h4, div_mul_eq_mul_div, div_le_one (by norm_num)]
              have hm : min 1 (2 * ‖(z : Euc 2)‖) ≤ 1 := min_le_left _ _
              nlinarith [norm_nonneg (z : Euc 2)]
            · push Not at h4
              rw [max_eq_right h4.le, div_mul_cancel₀ _ (by linarith)]
              exact min_le_left _ _⟩
        have hg1_eq : ∀ z : ClosedD2, (1 / 4 : ℝ) ≤ ‖(z : Euc 2)‖ → ‖(z : Euc 2)‖ ≤ 1 / 2 →
            g1 z = D (uIn z) := fun z h4 h2 => by
          apply congrArg D; apply Subtype.ext
          change (min 1 (2 * ‖(z : Euc 2)‖) / max (1 / 4) ‖(z : Euc 2)‖) • z.1 =
            if ‖(z : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • z.1 else 0
          rw [ite_eq_left_iff.mpr fun h => absurd h2 h,
            min_eq_right (by linarith), max_eq_right h4,
            mul_div_cancel_right₀ _ (by linarith)]
        obtain ⟨δ₀, hδ₀, h0⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hnorm_c) x
          (show (1 / 4 : ℝ) < ‖(x : Euc 2)‖ by linarith)
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hf1_at x heq.le) ε hε
        obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp (hf2_at x (by linarith)) ε hε
        refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun z hz => ?_⟩
        have hz4 : (1 / 4 : ℝ) < ‖(z : Euc 2)‖ := h0 (lt_of_lt_of_le hz (min_le_left _ _))
        have hfx_eq : f x = D (uIn x) := by dsimp only [f]; simp [heq]
        have hfx_g1 : f x = g1 x := hfx_eq.trans (hg1_eq x (by linarith) heq.le).symm
        have hfx_H : f x = H (sOf x, r2bProjS1 x.1) := by
          have hsx : sOf x = 1 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(x : Euc 2)‖)) = 1; rw [heq]; norm_num)
          have hpx : boundaryS1ToD2 (r2bProjS1 x.1) = uIn x := by
            apply Subtype.ext; change (r2bProjS1 x.1).1 = if ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • x.1 else 0
            rw [ite_eq_left_iff.mpr fun h => absurd heq.le h]
            unfold r2bProjS1; split_ifs with hxz
            · exfalso; rw [hxz, norm_zero] at heq; norm_num at heq
            · change ‖(x : Euc 2)‖⁻¹ • x.1 = (2 : ℝ) • x.1; rw [heq]; norm_num
          rw [hsx, hEnd, hpx, ← hfx_eq]
        by_cases hz2 : ‖(z : Euc 2)‖ ≤ 1 / 2
        · have hfz : f z = g1 z := by
            dsimp only [f]; rw [ite_eq_left_iff.mpr fun h => absurd hz2 h, hg1_eq z hz4.le hz2]
          rw [hfz, hfx_g1]
          exact h1 (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _)))
        · have hfz : f z = H (sOf z, r2bProjS1 z.1) := by
            dsimp only [f]; rw [ite_eq_right_iff.mpr fun h => absurd h hz2]
          rw [hfz, hfx_H]
          exact h2 (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_right _ _)))⟩

lemma bdyV2GlueHomotopyToDisk_props
    (H : C(unitInterval × BoundaryS1, M)) (D : C(ClosedD2, M))
    (hEnd : ∀ z : BoundaryS1, H (1, z) = D (boundaryS1ToD2 z)) :
    (∀ z : BoundaryS1, bdyV2GlueHomotopyToDisk H D hEnd (boundaryS1ToD2 z) = H (0, z)) ∧
    Set.range (bdyV2GlueHomotopyToDisk H D hEnd) ⊆ Set.range H ∪ Set.range D := by
  constructor
  · intro z
    have hzn : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    change (if ‖(z : Euc 2)‖ ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right_iff.mpr fun h => by linarith]
    congr 1; apply Prod.ext
    · exact Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(z : Euc 2)‖)) = 0; rw [hzn]; norm_num)
    · apply Subtype.ext; unfold r2bProjS1; split_ifs with h0
      · exfalso; change (z : Euc 2) = 0 at h0; rw [h0, norm_zero] at hzn; norm_num at hzn
      · change ‖(z : Euc 2)‖⁻¹ • z.1 = z.1; rw [hzn, inv_one, one_smul]
  · rintro _ ⟨x, rfl⟩
    change (if ‖(x : Euc 2)‖ ≤ 1 / 2 then _ else _) ∈ _
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

lemma bdyV2Ortho_eq_r2bNegOrthoS1 : bdyV2Ortho false = r2bNegOrthoS1 := by
  apply Subtype.ext; ext i; fin_cases i
  · change (bdyV2Ortho false : Euc 2) 0 = (r2bNegOrthoS1 : Euc 2) 0
    rw [(bdyV2Ortho_coords false).1, r2bNegOrthoS1_coords.1]
  · change (bdyV2Ortho false : Euc 2) 1 = (r2bNegOrthoS1 : Euc 2) 1
    rw [(bdyV2Ortho_coords false).2, r2bNegOrthoS1_coords.2]; simp [bdyV2AncSgn]

lemma bdyV2Ortho_eq_s32cOrthoS1 : bdyV2Ortho true = s32cOrthoS1 := by
  apply Subtype.ext; ext i; fin_cases i
  · change (bdyV2Ortho true : Euc 2) 0 = (s32cOrthoS1 : Euc 2) 0
    simp [(bdyV2Ortho_coords true).1, s32cOrthoS1]
  · change (bdyV2Ortho true : Euc 2) 1 = (s32cOrthoS1 : Euc 2) 1
    simp [(bdyV2Ortho_coords true).2, s32cOrthoS1, bdyV2AncSgn]

lemma bdyV2_neg_r2bUnitCircle_pi :
    -(r2bUnitCircle Real.pi : Euc 2) = torusBaseE0 ∧
    -(r2bUnitCircle (-Real.pi) : Euc 2) = torusBaseE0 := by
  constructor <;> (ext i; fin_cases i)
  · change -(r2bUnitCircle Real.pi : Euc 2) 0 = torusBaseE0 0
    rw [(bdyV2_r2bUnitCircle_coords Real.pi).1]; simp [torusBaseE0]
  · change -(r2bUnitCircle Real.pi : Euc 2) 1 = torusBaseE0 1
    rw [(bdyV2_r2bUnitCircle_coords Real.pi).2]; simp [torusBaseE0]
  · change -(r2bUnitCircle (-Real.pi) : Euc 2) 0 = torusBaseE0 0
    rw [(bdyV2_r2bUnitCircle_coords (-Real.pi)).1]; simp [torusBaseE0]
  · change -(r2bUnitCircle (-Real.pi) : Euc 2) 1 = torusBaseE0 1
    rw [(bdyV2_r2bUnitCircle_coords (-Real.pi)).2]; simp [torusBaseE0]

end GlueAndClosedHelpers

section ManifoldClosedHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `v6StepDKbB Qv` is closed in `M`. -/
lemma bdyV2_v6StepDKbB_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : IsClosed (v6StepDKbB Qv) := by
  have hAtt_cpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  refine (Qv.Q.transverse_lf.subset fun m =>
    ((Qv.Q.transverseSurface m).body.basisB_subset _).trans
      (Set.subset_union_left.trans Set.subset_union_left)).isClosed_iUnion fun m =>
    (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed

omit [SecondCountableTopology M] in
/-- Any `SmoothModelSurfaceStage4D` thickening is compact. -/
lemma bdyV2_surfaceStage_thickening_isCompact
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b) :
    IsCompact st.toThickened.thickening := by
  rw [st.thickening_eq]
  have h1 : IsCompact (st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos)) :=
    ((isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))).image_of_continuousOn
      (st.contMDiffOn_baseMap.continuousOn.mono st.base_subset_dom)
  have h2 : IsCompact (⋃ j₂ : Fin st.toThickened.genus, st.torusMap j₂ '' modelPuncturedTorus4D) :=
    isCompact_iUnion fun j₂ =>
      s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))
  exact h1.union h2

omit [SecondCountableTopology M] in
/-- Any height-1 `SmoothModelGrope4D` body carrier is compact. -/
lemma bdyV2_height1_bodyCarrier_isCompact
    {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1) :
    IsCompact G.bodyCarrier := by
  rw [bdyV2_height1_bodyCarrier_eq]; exact bdyV2_surfaceStage_thickening_isCompact G.stage

/-- Local finiteness of Stage-2 bodies gives closedness of both the full union `K_s2` and any
single-branch-omitted union `K_s2_other`. -/
lemma bdyV2_s2_closed_of_lf
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) :
    IsClosed (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) ∧
    ∀ (x₀ : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus),
      IsClosed (⋃ (x : Σ m : Qv.Q.S.κ,
          Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
        (_ : x ≠ x₀),
        Sum.elim (fun j' => (S2_r1.GA x.1 j').bodyCarrier)
          (fun j' => (S2_r1.GB x.1 j').bodyCarrier) x.2) := by
  constructor
  · exact hS2_lf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun j' =>
      (bdyV2_height1_bodyCarrier_isCompact _).isClosed.union
        (bdyV2_height1_bodyCarrier_isCompact _).isClosed
  · intro x₀
    have hEq : (⋃ (x : Σ m : Qv.Q.S.κ,
          Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
        (_ : x ≠ x₀),
        Sum.elim (fun j' => (S2_r1.GA x.1 j').bodyCarrier)
          (fun j' => (S2_r1.GB x.1 j').bodyCarrier) x.2) =
        ⋃ m : Qv.Q.S.κ, ⋃ (s : Fin (S1.T m).stage.toThickened.genus ⊕
            Fin (S1.T m).stage.toThickened.genus) (_ : (⟨m, s⟩ : _) ≠ x₀),
          Sum.elim (fun j' => (S2_r1.GA m j').bodyCarrier)
            (fun j' => (S2_r1.GB m j').bodyCarrier) s := by
      ext y; simp only [Set.mem_iUnion]; constructor
      · rintro ⟨⟨m, s⟩, hne, hy⟩; exact ⟨m, s, hne, hy⟩
      · rintro ⟨m, s, hne, hy⟩; exact ⟨⟨m, s⟩, hne, hy⟩
    rw [hEq]
    refine (hS2_lf.subset fun m => Set.iUnion₂_subset fun s _ => ?_).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun s => isClosed_iUnion_of_finite fun _ => by
        cases s <;> exact (bdyV2_height1_bodyCarrier_isCompact _).isClosed
    cases s with
    | inl j' => exact fun y hy => Set.mem_iUnion.mpr ⟨j', Or.inl hy⟩
    | inr j' => exact fun y hy => Set.mem_iUnion.mpr ⟨j', Or.inr hy⟩

/-- Every `p : StandardHandle` with `1 / 2 ≤ ‖p.1‖` lies in `puncturedDiscBase g hg`. -/
lemma bdyV2_outerHalf_mem_puncturedDiscBase {g : ℕ} (hg : 1 ≤ g)
    {p : StandardHandle} (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    p ∈ puncturedDiscBase g hg := fun j₂ => by
  by_contra hlt; push Not at hlt
  linarith [punctureBall_norm_lt_quarter hg j₂ hlt.le]

omit [SecondCountableTopology M] in
/-- Shrink normal radius `r₀ ≤ r_col` so the local Stage-2 seam-collar box
`{((1 - t) • rotAngle2D α (bdyV2Ortho ancPos), (1 + r₀) • z) | |α| ≤ α_hi, t_lo ≤ t ≤ t_hi}`
lies inside `U_shell` and avoids both `K_avoid` and `G.bodyCarrier`. -/
private lemma bdyV2_stage2_seam_collar_clear
    {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1)
    (ancPos : Bool) {t_lo t_hi α_hi : ℝ}
    (htlo0 : 0 < t_lo) (hthi_le : t_hi ≤ 1 / 4) (_hαhi0 : 0 < α_hi)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hG_shell : G.bodyCarrier ⊆ U_shell)
    (hOpen_avoid : Disjoint (G.bodyCarrier \ Set.range b.map) K_avoid) :
    ∃ r_col : ℝ, 0 < r_col ∧
      ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ r_col →
        ∀ (α t : ℝ) (z : BoundaryS1),
          |α| ≤ α_hi → t_lo ≤ t → t ≤ t_hi →
          let x := euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1, (1 + r₀) • z.1)
          x ∈ G.stage.baseOpenDom ∧
          G.stage.baseMap x ∈ U_shell ∧
          G.stage.baseMap x ∉ K_avoid ∧
          G.stage.baseMap x ∉ G.bodyCarrier := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    G.stage.isOpen_baseOpenDom hPB_cpt G.stage.base_subset_dom
    G.stage.contMDiffOn_baseMap G.stage.bij_fderiv_baseMap G.stage.injOn_base
  let K_tor : Set M := ⋃ j₂ : Fin G.stage.toThickened.genus, G.stage.torusMap j₂ '' modelPuncturedTorus4D
  have hKtor_cl : IsClosed K_tor := isClosed_iUnion_of_finite fun j₂ =>
    (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((G.stage.contMDiffOn_torusMap j₂).continuousOn.mono (G.stage.torus_subset_dom j₂))).isClosed
  let U_M : Set M := U_shell ∩ K_avoidᶜ ∩ K_torᶜ
  have hUM_open : IsOpen U_M := (hU_open.inter hK_cl.isOpen_compl).inter hKtor_cl.isOpen_compl
  let U_E : Set Euc4 := G.stage.baseOpenDom ∩ G.stage.baseMap ⁻¹' U_M
  have hUE_open : IsOpen U_E :=
    G.stage.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage G.stage.isOpen_baseOpenDom hUM_open
  let S_box : Set ((ℝ × ℝ) × ClosedD2) := (Set.Icc (-α_hi) α_hi ×ˢ Set.Icc t_lo t_hi) ×ˢ Set.univ
  have hSbox_cpt : IsCompact S_box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  let φ_box : (ℝ × ℝ) × ClosedD2 → Euc4 := fun q =>
    euc2ProdToEuc4 ((1 - q.1.2) • rotAngle2D q.1.1 (bdyV2Ortho ancPos).1, q.2.1)
  have hφ_c : Continuous φ_box := by
    have hrot : Continuous (fun α : ℝ => rotAngle2D α (bdyV2Ortho ancPos).1) := by
      have hEq : (fun α : ℝ => rotAngle2D α (bdyV2Ortho ancPos).1) = fun α =>
          WithLp.toLp 2 ![-(bdyV2AncSgn ancPos * Real.sin α), bdyV2AncSgn ancPos * Real.cos α] :=
        funext fun α => bdyV2_rotAngle2D_ortho ancPos α
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i => by
        fin_cases i
        · exact (continuous_const.mul Real.continuous_sin).neg
        · exact continuous_const.mul Real.continuous_cos
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.sub (continuous_snd.comp continuous_fst)).smul
        (hrot.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hBox_sub : φ_box '' S_box ⊆ U_E := by
    rintro _ ⟨⟨⟨α, t⟩, v⟩, ⟨⟨hα, ht⟩, _⟩, rfl⟩
    have hu_norm : ‖(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1‖ = 1 - t := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), norm_rotAngle2D,
        norm_eq_one_of_boundaryS1, mul_one]
    let p : StandardHandle :=
      (⟨(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1,
        mem_closedBall_zero_iff.mpr (by rw [hu_norm]; linarith [ht.1])⟩, v)
    have hp_pb : p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
      bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (by rw [hu_norm]; linarith [ht.2])
    have hp_dom : handleToEuc4 p ∈ G.stage.baseOpenDom := G.stage.base_subset_dom ⟨p, hp_pb, rfl⟩
    have hp_body : G.stage.baseMap (handleToEuc4 p) ∈ G.bodyCarrier := by
      rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq]
      exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    have hp_not_b : G.stage.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
      rintro ⟨q, hq⟩
      have hq_pb : q.1 ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
        bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos
          (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
      have hEq := G.stage.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩
        (hq.symm.trans (G.stage.agrees_b q).symm)
      have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      change ‖(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1‖ = ‖(q.1.1 : Euc 2)‖ at h1
      rw [hu_norm, mem_sphere_zero_iff_norm.mp q.2] at h1; linarith [ht.1]
    have hp_not_tor : G.stage.baseMap (handleToEuc4 p) ∉ K_tor := by
      intro hmt; rcases Set.mem_iUnion.mp hmt with ⟨j₂, hj₂⟩
      have hsm : G.stage.baseMap (handleToEuc4 p) ∈
          G.stage.baseMap '' (handleToEuc4 '' punctureSeam G.stage.toThickened.genus j₂) := by
        rw [← G.stage.base_inter_torus j₂]
        exact ⟨⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩, hj₂⟩
      rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
      have hq_pb := punctureSeam_subset_puncturedDiscBase G.stage.genus_pos j₂ hqs
      have hEq := G.stage.injOn_base ⟨q, hq_pb, rfl⟩ ⟨p, hp_pb, rfl⟩ hqe
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hlt := punctureBall_norm_lt_quarter G.stage.genus_pos j₂ (le_of_eq hqs)
      rw [h1] at hlt; change ‖(1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1‖ < 1 / 4 at hlt
      rw [hu_norm] at hlt; linarith [ht.2]
    exact ⟨hp_dom, ⟨⟨hG_shell hp_body, Set.disjoint_left.mp hOpen_avoid ⟨hp_body, hp_not_b⟩⟩, hp_not_tor⟩⟩
  obtain ⟨r_u, hru0, hru_sub⟩ := (hSbox_cpt.image hφ_c).exists_thickening_subset_open hUE_open hBox_sub
  refine ⟨min (r_u / 2) (r_inj / 2), lt_min (half_pos hru0) (half_pos hrinj0), fun r₀ hr₀0 hr₀le α t z hα ht1 ht2 => ?_⟩
  let u : Euc 2 := (1 - t) • rotAngle2D α (bdyV2Ortho ancPos).1
  let x₀ : Euc4 := euc2ProdToEuc4 (u, z.1)
  let x : Euc4 := euc2ProdToEuc4 (u, (1 + r₀) • z.1)
  have hdist : dist x x₀ = r₀ := by
    rw [dist_eq_norm]
    have hsub : x - x₀ = euc2ProdToEuc4 (0, r₀ • z.1) := by
      refine (map_sub euc2ProdToEuc4CLM (u, (1 + r₀) • z.1) (u, z.1)).symm.trans ?_
      apply congrArg euc2ProdToEuc4; apply Prod.ext
      · exact sub_self u
      · change (1 + r₀) • z.1 - z.1 = r₀ • z.1; rw [add_smul, one_smul, add_sub_cancel_left]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 (0, r₀ • z.1)‖ ^ 2 = r₀ ^ 2 := by
      have hz2 : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
        have h := congrArg (fun a : ℝ => a ^ 2) (norm_eq_one_of_boundaryS1 z)
        rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [euc2ProdToEuc4, mul_pow]; nlinarith [hz2]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (0, r₀ • z.1)), hr₀0]
  have hx₀_box : x₀ ∈ φ_box '' S_box :=
    ⟨((α, t), boundaryS1ToD2 z), ⟨⟨abs_le.mp hα, ⟨ht1, ht2⟩⟩, trivial⟩, rfl⟩
  have hx_UE : x ∈ U_E := hru_sub (Metric.mem_thickening_iff.mpr
    ⟨x₀, hx₀_box, by rw [hdist]; linarith [hr₀le.trans (min_le_left _ _)]⟩)
  have hu_norm : ‖u‖ = 1 - t := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by linarith [ht2]), norm_rotAngle2D,
      norm_eq_one_of_boundaryS1, mul_one]
  let p₀ : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by rw [hu_norm]; linarith [ht1])⟩, boundaryS1ToD2 z)
  have hx₀_pb : x₀ ∈ handleToEuc4 '' puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos :=
    ⟨p₀, bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos
      (by change (1 / 2 : ℝ) ≤ ‖u‖; rw [hu_norm]; linarith [ht2]), rfl⟩
  have hx_not_body : G.stage.baseMap x ∉ G.bodyCarrier := by
    intro hb; rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq] at hb
    rcases hb with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
    · have hEq := hrinj
        (Metric.mem_thickening_iff.mpr ⟨x₀, hx₀_pb, by rw [hdist]; linarith [hr₀le.trans (min_le_right _ _)]⟩)
        (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
      have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
      simp only [x, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    · exact hx_UE.2.2 htor
  exact ⟨hx_UE.1, hx_UE.2.1.1, hx_UE.2.1.2, hx_not_body⟩

/-- Disjointness of `r2bOrthoPathA` and `r2bOrthoPathB` from all Stage-2 bodies. -/
private lemma bdyV2_orthoPath_disj_s2
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB : Bool)
    (s : unitInterval) (v : ClosedD2) :
    let γ := if isB then r2bOrthoPathB else r2bOrthoPathA
    (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 v.1) ∉
      (⋃ m : Qv.Q.S.κ, ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier) := by
  obtain ⟨ht0, ht1⟩ := r2bSeamAngle_bounds
  cases isB <;> dsimp only
  · refine s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j
      (r2bOrthoPathA_props.2.2.1 s) ?_ ?_ v
    · let t : ℝ := -(1 - (s : ℝ)) * (Real.pi / 2) - (s : ℝ) * r2bSeamAngle
      change (r2bUnitCircle t : Euc 2) 0 ≥ 0
      rw [(bdyV2_r2bUnitCircle_coords t).1]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [t]; nlinarith [s.2.1, s.2.2], by dsimp only [t]; nlinarith [s.2.1, s.2.2]⟩
    · change (1 : ℝ) ≥ 0; norm_num
  · refine s32c_posQuad_disj_stage2_bodies Qv hLift S1 S2_r1 l j
      (r2bOrthoPathB_props.2.2.1 s) ?_ ?_ v
    · change (1 : ℝ) ≥ 0; norm_num
    · let t : ℝ := (1 - (s : ℝ)) * (Real.pi / 2) + (s : ℝ) * r2bSeamAngle
      change (r2bUnitCircle t : Euc 2) 0 ≥ 0
      rw [(bdyV2_r2bUnitCircle_coords t).1]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [t]; nlinarith [s.2.1, s.2.2], by dsimp only [t]; nlinarith [s.2.1, s.2.2]⟩

/-- Stage-2 open interior base disjoint from Stage-1 torus image (for `bdyV2_stage2_attach_slice_exit_4d`). -/
private lemma bdyV2_stage2_baseInt_disj_torus
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (isB : Bool) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let G_base : Euc4 → M := if isB then (S2_r1.GB l j').stage.baseMap else (S2_r1.GA l j').stage.baseMap
    ∀ (u v : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
      G_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
  intro j' G_base u v hu1 hu2 hv hmem
  have mk : ∀ {K' : Set M} {b : FramedDiskBoundary M K'} (G : SmoothModelGrope4D b 1),
      G.bodyCarrier ∩ (S1.T l).stage.toThickened.thickening = Set.range b.map →
      G.stage.baseMap (euc2ProdToEuc4 (u, v)) ∈ (S1.t l).torusMap j '' modelPuncturedTorus4D → False := by
    intro K' b G hseam hm
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu2.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hp_pb := bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (p := p) hu1
    have hp_body : G.stage.baseMap (handleToEuc4 p) ∈ G.bodyCarrier := by
      rw [bdyV2_height1_bodyCarrier_eq, G.stage.thickening_eq]
      exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    have hp_s1 : G.stage.baseMap (handleToEuc4 p) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hm⟩)
    rcases (hseam ▸ ⟨hp_body, hp_s1⟩ : G.stage.baseMap (handleToEuc4 p) ∈ Set.range b.map) with ⟨q, hq⟩
    have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase G.stage.genus_pos (p := q.1)
      (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
    have hEq := G.stage.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩
      (hq.symm.trans (G.stage.agrees_b q).symm)
    have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p] at h1
    rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
  cases isB
  · exact mk (S2_r1.GA l j') (S2_r1.seamA l j') hmem
  · exact mk (S2_r1.GB l j') (S2_r1.seamB l j') hmem

end ManifoldClosedHelpers

/-! ## Section 2: Master Stage-2 `GA` (`b_B`-Free) & `GB` (Vertical-Corridor) Anchor Cap Theorems -/

section Stage2GAGBAnchorCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-14-Free `GA` Anchor Meridian Cap from Any Stage-1 Ortho Cap (100% `b_B`-FREE!)**:
Requires `hTor_avoid` ONLY on `(S1.t l).torusMap j '' modelPuncturedTorus4D` (NOT on
`S1.B.swarmRetainedBase S1.ρ l`!), so `K_ext` may include ALL of `v0Stage4Obs_noCapBdy Qv`
(including own-label `swarmRound2ModelExactNeckAndSlab Qv l` and `outerCollarClosedHalf`)! -/
theorem bdyV2_stage2_GA_anchor_cap_nobB_of_orthoCap
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 torusBaseE0 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < 1 / 4 ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D_GA : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_GA (boundaryS1ToD2 z) =
            (S2_r1.GA l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D_GA)
            (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range D_GA ⊆ U_shell := by
  intro j' K_s2
  let GA := S2_r1.GA l j'
  obtain ⟨_, hS2_other_cl_all⟩ := bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inl j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  have hKother_cl : IsClosed K_other := hS2_other_cl_all ⟨l, Sum.inl j'⟩
  -- 1. Signed Stage-2 attaching-slice exit at `isB = false, ancPos = false` (`r2bNegOrthoS1`):
  obtain ⟨δ_seam, ε_star, hδs0, hδs_le, hεs0, _, _, hExit⟩ :=
    bdyV2_stage2_attach_slice_exit_4d false false
      ((S1.t l).htor_open j) ((S1.t l).htor_dom j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
      GA.stage.isOpen_baseOpenDom
      ((Set.image_mono fun p hp => bdyV2_outerHalf_mem_puncturedDiscBase GA.stage.genus_pos hp).trans
        GA.stage.base_subset_dom)
      GA.stage.contMDiffOn_baseMap GA.stage.bij_fderiv_baseMap
      (fun p => (GA.stage.agrees_b p).trans ((S1.stage1_basis_props l).2.2.1 j p))
      (bdyV2_stage2_baseInt_disj_torus Qv hLift S1 S2_r1 l j false)
  -- 2. Far Stage-2 body & other branches avoid the orthogonal cylinder `C_{ε₁}`:
  obtain ⟨ε_c, hεc0, _, hCyl_far⟩ := bdyV2_stage2_far_body_and_cyl_clear Qv hLift S1 S2_r1 l j
    false false hδs0 hδs_le hK_cl hU_open hTor_avoid hTor_shell hKother_cl
  -- 3. `b_B`-free Stage-1 ortho meridian cap at `(r2bNegOrthoS1, torusBaseE0)`:
  obtain ⟨ε_μ, hεμ0, hDμ_fam⟩ := hOrthoCap
  -- 4. Full cylinder `(θ = r2bNegOrthoS1)` avoids `v6StepDKbB Qv` & lies in `torusOpenDom j`:
  have hCyl_bB : ∃ ε_b : ℝ, 0 < ε_b ∧ ε_b ≤ 1 / 8 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_b → ∀ (w : BoundaryS1) (y : ℝ),
        let z := torusThickMap r2bNegOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) ((1 + ε) • w.1)
        z ∈ (S1.t l).torusOpenDom j ∧ (S1.t l).torusMap j z ∉ v6StepDKbB Qv := by
    have hQ : (7 / 16 : ℝ) ^ 2 < ‖(r2bNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 := by
      have : ‖(r2bNegOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [r2bNegOrthoS1_coords.1, r2bNegOrthoS1_coords.2, torusBaseE0]; norm_num
      linarith
    cases hk : S1.kind l j with
    | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
      obtain ⟨ε_lf, hεlf0, hεlf8, hlf⟩ := v0_stage1_localFill_collar_clear_capBdy
        Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hk
      refine ⟨ε_lf, hεlf0, hεlf8, fun ε hε0 hεle w y => ?_⟩
      obtain ⟨hdom, _, hdisj⟩ := hlf ε hε0 hεle
      let φ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hmemT : torusThickMap r2bNegOrthoS1.1 φ.1 ((1 + ε) • w.1) ∈
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
        ⟨((r2bNegOrthoS1, φ), (1 + ε) • w.1), ⟨bdyV2Ortho_eq_r2bNegOrthoS1 ▸
          bdyV2Ortho_mem_torusPunctured2D_left false φ, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
      exact ⟨hdom hmemT, fun hb => Set.disjoint_left.mp hdisj ⟨_, hmemT, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)⟩
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      have hkk := hKind l j; have hke := hExt l j; rw [hk] at hkk hke
      obtain ⟨hα0, hα200, hρ8, _, _⟩ := hkk
      obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hke
      refine ⟨min (ε_ext / 2) (1 / 8 : ℝ), lt_min (half_pos hεext0) (by norm_num), min_le_right _ _,
        fun ε hε0 hεle w y => ?_⟩
      let φ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hvn : ‖(1 + ε) • w.1‖ = 1 + ε := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
      have hhe := hExt_eq r2bNegOrthoS1 φ ((1 + ε) • w.1)
        (by nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖])
        (by rw [hvn]; linarith [hεle.trans (min_le_left _ _)])
      refine ⟨hhe.1, fun hb => ?_⟩
      rw [hhe.2] at hb
      have h54 : ∀ i : Fin 2, |((1 + ε) • w.1) i| < 5 / 4 := fun i => by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + ε) • w.1) i).trans_eq hvn
        linarith [hεle.trans (min_le_right _ _)]
      exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        (by linarith : -Real.pi / 2 ≤ -(Real.pi / 2)) (by linarith [Real.pi_pos]) φ (h54 0) (h54 1) hb
  obtain ⟨ε_b, hεb0, _, hCyl_bB_at⟩ := hCyl_bB
  -- 5. Fix ONE `ε₁`, obtain `(t_lo, t_hi, α_hi, t_anc, r_pos)`, and obtain `D_μ`:
  let ε₁ : ℝ := min (min ε_star ε_c) (min ε_μ ε_b)
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hεs0 hεc0) (lt_min hεμ0 hεb0)
  have hε₁_star : ε₁ ≤ ε_star := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁_c : ε₁ ≤ ε_c := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_μ : ε₁ ≤ ε_μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_b : ε₁ ≤ ε_b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D_μ, hDμ_bdry, hDμ_avoid, hDμ_shell⟩ := hDμ_fam ε₁ hε₁0 hε₁_μ
  obtain ⟨t_lo, t_hi, α_hi, t_anc, r_pos, htlo0, htanc_lo, htanc_hi, hthi_lt, hαhi0, _, hrpos0, hrpos16, hExit_r⟩ :=
    hExit ε₁ hε₁0 hε₁_star
  -- 6. Shrink `r₀ ≤ r_col` so `H_seam` collar avoids `K_ext ∪ v6StepDKbB ∪ S1.T l ∪ K_other ∪ GA`:
  let K_seam_av : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKsav_cl : IsClosed K_seam_av :=
    ((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hOpen_av : Disjoint (GA.bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j').map) K_seam_av := by
    rw [Set.disjoint_left]; rintro y ⟨hyG, hynB⟩ hm
    rcases hm with ((hKe | hKb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGA_avoid hyG hKe
    · exact Set.disjoint_left.mp (W3.openBody_clear_v6KbB l j').1 ⟨hyG, hynB⟩ hKb
    · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  obtain ⟨r_col, hrcol0, hSeamCol⟩ := bdyV2_stage2_seam_collar_clear GA false htlo0
    (hthi_lt.le.trans hδs_le) hαhi0 hKsav_cl hU_open hGA_shell hOpen_av
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap r2bNegOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) ((1 + ε₁) • q.1.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const.prodMk (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg).prodMk
           ((continuous_subtype_val.comp continuous_fst).const_smul (1 + ε₁))))
       fun q => (hCyl_bB_at ε₁ hε₁0 hε₁_b q.1 q.2).1⟩
  have hF_tau : ∀ x y : ℝ,
      F_cyl (r2bUnitCircle x, y) = (S1.t l).torusMap j (bdyV2_tau false false (WithLp.toLp 2 ![0, y, x, ε₁])) := by
    intro x y; apply congrArg ((S1.t l).torusMap j)
    unfold bdyV2_tau; simp [bdyV2Ortho_eq_r2bNegOrthoS1, bdyV2NormSgn, rotAngle2D_zero]
  refine ⟨t_anc, min r_pos r_col, by linarith, by linarith, lt_min hrpos0 hrcol0,
    (min_le_left _ _).trans hrpos16, fun r₀ hr₀0 hr₀le => ?_⟩
  obtain ⟨p_in, θ₀, H_seam, hp_bd, _, _, _, hRay, hBack, hH0, hH1, hHbox⟩ :=
    hExit_r r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
  obtain ⟨H_rad, D_outer, hR0, hR1, hR_ray, hDout_sub⟩ :=
    bdyV2_stage2_outer_commutator_cap_of_pIn F_cyl D_μ
      (fun z => by change (S1.t l).torusMap j _ = _; rw [bdyV2_neg_r2bUnitCircle_pi.1, hDμ_bdry z])
      (fun z => by change (S1.t l).torusMap j _ = _; rw [bdyV2_neg_r2bUnitCircle_pi.2, hDμ_bdry z])
      p_in
      (fun z hz => by have := (hp_bd z).1; rw [hz, norm_zero] at this; norm_num at this)
      (fun z => ⟨by linarith [(hp_bd z).2.1, Real.pi_gt_three], by linarith [(hp_bd z).2.2, Real.pi_gt_three]⟩)
  have hGlue : ∀ z : BoundaryS1, H_seam (1, z) = H_rad (0, z) := fun z => by
    rw [hH1 z, hR0 z, hF_tau]
  let H_all := bdyV2ConcatHomotopy H_seam H_rad hGlue
  obtain ⟨hA0, hA1, hA_mem⟩ := bdyV2ConcatHomotopy_props H_seam H_rad hGlue
  let D_GA := bdyV2GlueHomotopyToDisk H_all D_outer (fun z => (hA1 z).trans (hR1 z))
  obtain ⟨hDG0, hDG_sub⟩ := bdyV2GlueHomotopyToDisk_props H_all D_outer (fun z => (hA1 z).trans (hR1 z))
  -- Common cylinder-point clearance (outside `K_seam`):
  have hCyl_pt_ok : ∀ x y : ℝ,
      (∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
        (S1.t l).torusMap j (bdyV2_tau false false (WithLp.toLp 2 ![0, y, x, ε₁])) ≠
          GA.stage.baseMap (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho false).1, v))) →
      F_cyl (r2bUnitCircle x, y) ∈ U_shell ∧
      F_cyl (r2bUnitCircle x, y) ∉
        K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2 := fun x y hns => by
    obtain ⟨_, hsh, hne, hns1, hnfar, hnoth⟩ := hCyl_far y x ε₁ hε₁0 hε₁_c
    rw [hF_tau]
    refine ⟨hsh, fun hm => ?_⟩
    rcases hm with ((hKe | hKb) | hS1) | hKs2
    · exact hne hKe
    · exact (hCyl_bB_at ε₁ hε₁0 hε₁_b (r2bUnitCircle x) y).2 (by rw [← hF_tau] at hKb; exact hKb)
    · exact hns1 hS1
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; refine hnfar ⟨hGA, ?_⟩
          rintro ⟨_, ⟨α, t, v, hα, ht0, htl, hv, rfl⟩, hEq⟩
          exact hns α t v hα ht0 htl hv hEq.symm
        · exact (hnoth m j'').1 (by simp) he hGA
      · exact (hnoth m j'').2.2.2 (by simp) hGB
  refine ⟨D_GA, fun z => by rw [hDG0 z, hA0 z, hH0 z, bdyV2Ortho_eq_r2bNegOrthoS1], ?_, ?_⟩
  · rw [Set.disjoint_left]; intro pt hpt hbad
    rcases hDG_sub hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq] at hbad
        obtain ⟨_, _, hnav, hnb⟩ := hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2
        rcases hbad with ((hKe | hKb) | hS1) | hKs2
        · exact hnav (Or.inl (Or.inl (Or.inl hKe)))
        · exact hnav (Or.inl (Or.inl (Or.inr hKb)))
        · exact hnav (Or.inl (Or.inr hS1))
        · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases hj'' with hGA | hGB
          · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
            · cases he; exact hnb hGA
            · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
                Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGA⟩⟩))
          · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
              Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGB⟩⟩))
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq] at hbad
        exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).2 hbad
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hbad
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).2 hbad
      · exact Set.disjoint_left.mp hDμ_avoid hDμm (by
          rcases hbad with ((hKe | hKb) | hS1) | hKs2
          · exact Or.inl (Or.inl (Or.inl hKe))
          · exact Or.inl (Or.inr hKb)
          · exact Or.inr hS1
          · exact Or.inl (Or.inl (Or.inr hKs2)))
  · rintro pt hpt
    rcases hDG_sub hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ]; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq]; exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.1
      · dsimp only at hτ; rw [← hτ]; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq]; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).1
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq]
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).1
      · exact hDμ_shell hDμm

/-- Corollary instantiating `bdyV2_stage2_GA_anchor_cap_nobB_of_orthoCap` via `R2B_05B3A` when
`S1.T l` is disjoint from `K_ext`. -/
theorem bdyV2_stage2_GA_anchor_cap_nobB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < 1 / 4 ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D_GA : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_GA (boundaryS1ToD2 z) =
            (S2_r1.GA l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • r2bNegOrthoS1.1, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D_GA)
            (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range D_GA ⊆ U_shell := by
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  have hTor_sub_S1 : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  exact bdyV2_stage2_GA_anchor_cap_nobB_of_orthoCap Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3
    hS2_lf l j hK_cl hU_open (hS1_avoid.mono_left hTor_sub_S1) (hTor_sub_S1.trans hS1_shell)
    hGA_avoid hGA_shell
    (r2b_stage1_ortho_meridian_cap_nobB_A Qv hLift hCorner_pw S1 hKind hExt S2_r1 S' l j
      (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
      ((hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
        Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j'')).union_right
        (Set.disjoint_iUnion_right.mpr fun k => hS'_cap l k))
      hSph_shell
      (((hS1_avoid.mono_left hRet_sub_S1).union_right
        (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)).union_right
        (Set.disjoint_iUnion_right.mpr fun k => W3.toV2.hRetBase_clear_capBdy k l))
      (hRet_sub_S1.trans hS1_shell)
      (fun s v => by
        have hmS1 : (S1.t l).torusMap j (torusThickMap (r2bOrthoPathA s).1.1 (r2bOrthoPathA s).2.1 v.1) ∈
            (S1.T l).stage.toThickened.thickening :=
          hTor_sub_S1 ⟨_, ⟨(r2bOrthoPathA s, v), ⟨r2bOrthoPathA_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩
        exact ⟨fun hm => hm.elim (Set.disjoint_left.mp hS1_avoid hmS1)
          (bdyV2_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j false s v), hS1_shell hmS1⟩))

/-- **Obstruction-14-Free `GB` Anchor Vertical-Corridor Data from Any Stage-1 Ortho Cap**:
Requires `hTor_avoid` ONLY on `(S1.t l).torusMap j '' modelPuncturedTorus4D` (NOT on
`S1.B.swarmRetainedBase S1.ρ l`!), so `K_ext` may include ALL of `v0Stage4Obs_noCapBdy Qv`! -/
theorem bdyV2_stage2_GB_anchor_corridor_data_of_orthoCap
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell)
    (hOrthoCap : ∃ ε_μ : ℝ, 0 < ε_μ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_μ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor)
            ((K_ext ∪ ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
                (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ∪
              v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < 1 / 4 ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_seam_rad : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
          (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_seam_rad (0, z) =
            (S2_r1.GB l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_seam_rad (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_seam_rad ∪ Set.range D_outer)
            (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range H_seam_rad ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_seam_rad) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_seam_rad (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv) := by
  intro j' K_s2
  let GB := S2_r1.GB l j'
  obtain ⟨_, hS2_other_cl_all⟩ := bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf
  let K_other : Set M := ⋃ (x : Σ m : Qv.Q.S.κ,
      Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
    (_ : x ≠ ⟨l, Sum.inr j'⟩),
    Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
      (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2
  have hKother_cl : IsClosed K_other := hS2_other_cl_all ⟨l, Sum.inr j'⟩
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) := by
    haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let p₀ : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (W3.toV2.M_B k).disc.framing) := by
      refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf fun R => ?_
      obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
      refine ⟨R + L, fun k x hx hxr => ?_⟩
      let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
      have hy_MB : y ∈ Set.range (W3.toV2.M_B k).disc.framing :=
        ⟨p₀.1, (W3.toV2.M_B k).disc.agrees_boundary p₀⟩
      have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
        Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
      have hd : |(r x).1 - (r y).1| ≤ L := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (W3.toV2.validMB.hSmall k x hx y hy_MB).le.trans (hL _ hxr)
      exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
    exact (hMB_lf.subset fun k => (W3.toV2.M_B k).disc.range_core_subset).isClosed_iUnion fun k =>
      (isCompact_range (W3.toV2.M_B k).disc.core.continuous).isClosed
  -- 1. Signed Stage-2 attaching-slice exit at `isB = true, ancPos = true` (`s32cOrthoS1`):
  obtain ⟨δ_seam, ε_star, hδs0, hδs_le, hεs0, _, _, hExit⟩ :=
    bdyV2_stage2_attach_slice_exit_4d true true
      ((S1.t l).htor_open j) ((S1.t l).htor_dom j) ((S1.t l).htor_cd j)
      ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
      GB.stage.isOpen_baseOpenDom
      ((Set.image_mono fun p hp => bdyV2_outerHalf_mem_puncturedDiscBase GB.stage.genus_pos hp).trans
        GB.stage.base_subset_dom)
      GB.stage.contMDiffOn_baseMap GB.stage.bij_fderiv_baseMap
      (fun p => (GB.stage.agrees_b p).trans ((S1.stage1_basis_props l).2.2.2 j p))
      (bdyV2_stage2_baseInt_disj_torus Qv hLift S1 S2_r1 l j true)
  -- 2. Far Stage-2 body & other branches avoid `C_{ε₁}`:
  obtain ⟨ε_c, hεc0, _, hCyl_far⟩ := bdyV2_stage2_far_body_and_cyl_clear Qv hLift S1 S2_r1 l j
    true true hδs0 hδs_le hK_cl hU_open hTor_avoid hTor_shell hKother_cl
  -- 3. `b_B`-free Stage-1 ortho meridian cap at `(torusBaseE0, s32cOrthoS1)`:
  obtain ⟨ε_μ, hεμ0, hDμ_fam⟩ := hOrthoCap
  -- 4. Stage-1 torus collar avoids `v6StepDKMB Qv W3.toV2.M_B` & lies in `torusOpenDom j`:
  obtain ⟨ε_mb, hεmb0, _, hCol_mb⟩ := v0_torus_collar_clear_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 l j
    hK_cl hU_open hTor_avoid hTor_shell
  -- 5. Wide corridor `|x| ≤ 2 / 5 ∨ x = π` avoids `v6StepDKbB Qv`:
  have hCor_bB : ∃ ε_b : ℝ, 0 < ε_b ∧ ε_b ≤ 1 / 8 ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_b → ∀ (x y : ℝ), (|x| ≤ 2 / 5 ∨ x = Real.pi) →
        (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1
          ((1 + ε) • (-(r2bUnitCircle x : Euc 2)))) ∉ v6StepDKbB Qv := by
    have hQ : ∀ θ : BoundaryS1, (7 / 16 : ℝ) ^ 2 <
        ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 := fun θ => by
      have : ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [s32cOrthoS1, torusBaseE0]; norm_num
      nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
    cases hk : S1.kind l j with
    | localFill V fill htor_eq hlr hlot hloc hfor hsm =>
      obtain ⟨ε_lf, hεlf0, hεlf8, hlf⟩ := v0_stage1_localFill_collar_clear_capBdy
        Qv hLift S1 hKind l j V fill htor_eq hlr hlot hloc hfor hsm hk
      refine ⟨ε_lf, hεlf0, hεlf8, fun ε hε0 hεle x y _ => ?_⟩
      obtain ⟨_, _, hdisj⟩ := hlf ε hε0 hεle
      let θ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hmemT : torusThickMap θ.1 s32cOrthoS1.1 ((1 + ε) • (-(r2bUnitCircle x : Euc 2))) ∈
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
        ⟨((θ, s32cOrthoS1), (1 + ε) • (-(r2bUnitCircle x : Euc 2))),
          ⟨bdyV2Ortho_eq_s32cOrthoS1 ▸ bdyV2Ortho_mem_torusPunctured2D_right true θ,
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg,
                norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
      exact fun hb => Set.disjoint_left.mp hdisj ⟨_, hmemT, rfl⟩
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      obtain ⟨ε_ext, hεext0, hwide⟩ := r2b_stage2_parTorus_wide_corridor_of_extClear
        Qv hLift hCorner_pw S1 hExt l j m sgn α ρ hα hρ0 hρ hA hB hk
      refine ⟨min (ε_ext / 2) (1 / 16 : ℝ), lt_min (half_pos hεext0) (by norm_num),
        (min_le_right _ _).trans (by norm_num), fun ε hε0 hεle x y hx => ?_⟩
      let θ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
      have hlt : ε < min ε_ext (1 / 8 : ℝ) := lt_min
        (by linarith [hεle.trans (min_le_left _ _)]) (by linarith [hεle.trans (min_le_right _ _)])
      exact fun hb => hwide ε hε0 hlt θ s32cOrthoS1 (hQ θ) true x hx
        (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)
  obtain ⟨ε_b, hεb0, _, hCor_bB_at⟩ := hCor_bB
  -- 6. Fix ONE `ε₁`, construct `F_cyl`, `D_μ`, and get `(t_lo, t_hi, α_hi, t_anc, r_pos)`:
  let ε₁ : ℝ := min (min (min ε_star ε_c) ε_μ) (min ε_mb ε_b)
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (lt_min hεs0 hεc0) hεμ0) (lt_min hεmb0 hεb0)
  have hε₁_star : ε₁ ≤ ε_star := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε₁_c : ε₁ ≤ ε_c := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₁_μ : ε₁ ≤ ε_μ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁_mb : ε₁ ≤ ε_mb := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_b : ε₁ ≤ ε_b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hTcol_dom, _, _, hTcol_noMB, _⟩ := hCol_mb ε₁ hε₁0 hε₁_mb
  obtain ⟨D_tor, hDtor_bdry, hDtor_avoid, hDtor_shell⟩ := hDμ_fam ε₁ hε₁0 hε₁_μ
  let D_μ : C(ClosedD2, M) :=
    ⟨fun u => D_tor ⟨-u.1, by rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp u.2⟩,
     D_tor.continuous.comp (Continuous.subtype_mk continuous_subtype_val.neg fun u => by
       change -u.1 ∈ ClosedD2; rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp u.2)⟩
  have hDμ_sub : Set.range D_μ ⊆ Set.range D_tor := by rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
  have hCyl_mem_Tcol : ∀ (w : BoundaryS1) (y : ℝ),
      torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1 ((1 + ε₁) • (-w.1)) ∈
        (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε₁)) := fun w y => by
    let θ : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
    exact ⟨((θ, s32cOrthoS1), (1 + ε₁) • (-w.1)),
      ⟨bdyV2Ortho_eq_s32cOrthoS1 ▸ bdyV2Ortho_mem_torusPunctured2D_right true θ,
        mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_neg,
            norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s32cOrthoS1.1 ((1 + ε₁) • (-q.1.1))),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         (((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg.prodMk continuous_const).prodMk
           ((continuous_subtype_val.comp continuous_fst).neg.const_smul (1 + ε₁))))
       fun q => hTcol_dom (hCyl_mem_Tcol q.1 q.2)⟩
  have hF_tau : ∀ x y : ℝ,
      F_cyl (r2bUnitCircle x, y) = (S1.t l).torusMap j (bdyV2_tau true true (WithLp.toLp 2 ![0, y, x, ε₁])) := by
    intro x y; apply congrArg ((S1.t l).torusMap j)
    unfold bdyV2_tau; simp only [bdyV2Ortho_eq_s32cOrthoS1, bdyV2NormSgn, rotAngle2D_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]
    congr 1; rw [smul_neg, ← neg_smul]; congr 1; ring
  obtain ⟨t_lo, t_hi, α_hi, t_anc, r_pos, htlo0, htanc_lo, htanc_hi, hthi_lt, hαhi0, _, hrpos0, hrpos16, hExit_r⟩ :=
    hExit ε₁ hε₁0 hε₁_star
  -- 7. Shrink `r₀ ≤ r_col` so `H_seam` collar avoids `K_ext ∪ v6StepDKbB ∪ v6StepDKMB ∪ S1.T l ∪ K_other ∪ GB`:
  let K_seam_av : Set M :=
    K_ext ∪ v6StepDKbB Qv ∪ v6StepDKMB Qv W3.toV2.M_B ∪ (S1.T l).stage.toThickened.thickening ∪ K_other
  have hKsav_cl : IsClosed K_seam_av :=
    (((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union hKMB_cl).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hKother_cl
  have hOpen_av : Disjoint (GB.bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j').map) K_seam_av := by
    rw [Set.disjoint_left]; rintro y ⟨hyG, hynB⟩ hm
    rcases hm with (((hKe | hKb) | hKmb) | hS1) | hKo
    · exact Set.disjoint_left.mp hGB_avoid hyG hKe
    · exact Set.disjoint_left.mp (W3.openBody_clear_v6KbB l j').2 ⟨hyG, hynB⟩ hKb
    · rcases Set.mem_iUnion.mp hKmb with ⟨k, hk⟩
      exact Set.disjoint_left.mp (W3.toV2.hS2Body_clear_exact k l j').2 hyG (Or.inr hk)
    · exact hynB (S2_r1.seamB l j' ▸ ⟨hyG, hS1⟩)
    · rcases Set.mem_iUnion.mp hKo with ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
      exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx
  obtain ⟨r_col, hrcol0, hSeamCol⟩ := bdyV2_stage2_seam_collar_clear GB true htlo0
    (hthi_lt.le.trans hδs_le) hαhi0 hKsav_cl hU_open hGB_shell hOpen_av
  refine ⟨t_anc, min r_pos r_col, by linarith, by linarith, lt_min hrpos0 hrcol0,
    (min_le_left _ _).trans hrpos16, fun r₀ hr₀0 hr₀le => ?_⟩
  obtain ⟨p_in, θ₀, H_seam, hp_bd, _, hθ₀_z, hθ₀_pos, hRay, hBack, hH0, hH1, hHbox⟩ :=
    hExit_r r₀ hr₀0 (hr₀le.trans (min_le_left _ _))
  obtain ⟨H_rad, D_outer, hR0, hR1, hR_ray, hDout_sub⟩ :=
    bdyV2_stage2_outer_commutator_cap_of_pIn F_cyl D_μ
      (fun z => by
        let nz : BoundaryS1 := ⟨-z.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        change (S1.t l).torusMap j _ = D_tor (boundaryS1ToD2 nz)
        rw [bdyV2_neg_r2bUnitCircle_pi.1, hDtor_bdry nz])
      (fun z => by
        let nz : BoundaryS1 := ⟨-z.1, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_one_of_boundaryS1]⟩
        change (S1.t l).torusMap j _ = D_tor (boundaryS1ToD2 nz)
        rw [bdyV2_neg_r2bUnitCircle_pi.2, hDtor_bdry nz])
      p_in
      (fun z hz => by have := (hp_bd z).1; rw [hz, norm_zero] at this; norm_num at this)
      (fun z => ⟨by linarith [(hp_bd z).2.1, Real.pi_gt_three], by linarith [(hp_bd z).2.2, Real.pi_gt_three]⟩)
  -- Corridor half-width `δ_arc > 0` around exact IVT zero `θ₀`:
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(p_in z) 0| |(p_in z) 1| := fun z => by
    by_contra hle; push Not at hle
    have h0 : (p_in z) 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have h1 : (p_in z) 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    have hnz : p_in z = 0 := by ext i; fin_cases i <;> assumption
    have := (hp_bd z).1; rw [hnz, norm_zero] at this; norm_num at this
  let g_cor : ℝ → ℝ := fun θ =>
    (Real.pi / max |(p_in (r2bUnitCircle θ)) 0| |(p_in (r2bUnitCircle θ)) 1|) *
      |(p_in (r2bUnitCircle θ)) 0|
  have hg_cont : Continuous g_cor :=
    (continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (p_in.continuous.comp r2bUnitCircle_continuous)).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (p_in.continuous.comp r2bUnitCircle_continuous)).abs))
      fun θ => (hmax_pos (r2bUnitCircle θ)).ne').mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (p_in.continuous.comp r2bUnitCircle_continuous)).abs
  have hg_zero : g_cor θ₀ = 0 := by dsimp only [g_cor]; rw [hθ₀_z, abs_zero, mul_zero]
  obtain ⟨δ_raw, hδr0, hδr⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (2 / 5 : ℝ) (by norm_num)
  let δ_arc : ℝ := δ_raw / 2
  have hδa0 : 0 < δ_arc := half_pos hδr0
  have hGlue : ∀ z : BoundaryS1, H_seam (1, z) = H_rad (0, z) := fun z => by
    rw [hH1 z, hR0 z, hF_tau]
  let H_sr := bdyV2ConcatHomotopy H_seam H_rad hGlue
  obtain ⟨hA0, hA1, hA_mem⟩ := bdyV2ConcatHomotopy_props H_seam H_rad hGlue
  have hCyl_pt_ok : ∀ x y : ℝ,
      (∀ (α t : ℝ) (v : Euc 2), |α| < δ_seam → 0 ≤ t → t < δ_seam → ‖v‖ ≤ 1 →
        (S1.t l).torusMap j (bdyV2_tau true true (WithLp.toLp 2 ![0, y, x, ε₁])) ≠
          GB.stage.baseMap (euc2ProdToEuc4 ((1 - t) • rotAngle2D α (bdyV2Ortho true).1, v))) →
      F_cyl (r2bUnitCircle x, y) ∈ U_shell ∧
      F_cyl (r2bUnitCircle x, y) ∉ K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2 := fun x y hns => by
    obtain ⟨_, hsh, hne, hns1, hnfar, hnoth⟩ := hCyl_far y x ε₁ hε₁0 hε₁_c
    rw [hF_tau]
    refine ⟨hsh, fun hm => ?_⟩
    rcases hm with (hKe | hS1) | hKs2
    · exact hne hKe
    · exact hns1 hS1
    · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      rcases hj'' with hGA | hGB
      · exact (hnoth m j'').2.1 rfl hGA
      · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
        · cases he; refine hnfar ⟨hGB, ?_⟩
          rintro ⟨_, ⟨α, t, v, hα, ht0, htl, hv, rfl⟩, hEq⟩
          exact hns α t v hα ht0 htl hv hEq.symm
        · exact (hnoth m j'').2.2.1 rfl he hGB
  refine ⟨H_sr, D_outer, θ₀, δ_arc, hδa0,
    fun z => by rw [hA0 z, hH0 z, bdyV2Ortho_eq_s32cOrthoS1],
    fun z => (hA1 z).trans (hR1 z), ?_, ?_, ?_, ?_, ?_⟩
  · -- Disjoint from `K_ext ∪ S1.T l ∪ K_s2`:
    rw [Set.disjoint_left]; intro pt hpt hbad
    rcases hpt with ⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq] at hbad
        obtain ⟨_, _, hnav, hnb⟩ := hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2
        rcases hbad with (hKe | hS1) | hKs2
        · exact hnav (Or.inl (Or.inl (Or.inl (Or.inl hKe))))
        · exact hnav (Or.inl (Or.inr hS1))
        · rcases Set.mem_iUnion.mp hKs2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          rcases hj'' with hGA | hGB
          · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩,
              Set.mem_iUnion.mpr ⟨(fun h => by cases h), hGA⟩⟩))
          · by_cases he : (⟨m, j''⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus) = ⟨l, j'⟩
            · cases he; exact hnb hGB
            · exact hnav (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩,
                Set.mem_iUnion.mpr ⟨fun h => he (by cases h; rfl), hGB⟩⟩))
      · dsimp only at hτ; rw [← hτ] at hbad; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq] at hbad; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).2 hbad
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hbad
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).2 hbad
      · exact Set.disjoint_left.mp hDtor_avoid (hDμ_sub hDμm) (by
          rcases hbad with (hKe | hS1) | hKs2
          · exact Or.inl (Or.inl (Or.inl hKe))
          · exact Or.inr hS1
          · exact Or.inl (Or.inl (Or.inr hKs2)))
  · -- Subset of `U_shell`:
    rintro pt (⟨⟨s, z⟩, rfl⟩ | ⟨u, rfl⟩)
    · rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
      · dsimp only at hτ; rw [← hτ]; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
        rw [hEq]; exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.1
      · dsimp only at hτ; rw [← hτ]; obtain ⟨lam, hl1, hl0, hly, _, hEq⟩ := hR_ray τ z
        rw [hEq]; exact (hCyl_pt_ok _ _ (hRay z lam hl1 hl0 hly)).1
    · rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, hy⟩, hEq⟩ | hDμm
      · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq]
        exact (hCyl_pt_ok Real.pi y (hBack y (abs_le.mpr hy))).1
      · exact hDtor_shell (hDμ_sub hDμm)
  · -- `H_seam_rad` avoids `v6StepDKMB Qv W3.toV2.M_B`:
    rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hmb
    rcases hA_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hmb; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ z
      rw [hEq] at hmb
      exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t z hα ht1 ht2).2.2.1
        (Or.inl (Or.inl (Or.inr hmb)))
    · dsimp only at hτ; rw [← hτ] at hmb; obtain ⟨lam, _, _, _, _, hEq⟩ := hR_ray τ z
      rw [hEq] at hmb
      exact Set.disjoint_left.mp hTcol_noMB ⟨_, hCyl_mem_Tcol _ _, rfl⟩ hmb
  · -- `D_outer` avoids `v6StepDKbB Qv`:
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hb
    rcases hDout_sub ⟨u, rfl⟩ with ⟨⟨w, y⟩, ⟨hw, _⟩, hEq⟩ | hDμm
    · rw [show w = r2bUnitCircle Real.pi from hw] at hEq; rw [← hEq] at hb
      exact hCor_bB_at ε₁ hε₁0 hε₁_b Real.pi y (Or.inr rfl) hb
    · exact Set.disjoint_left.mp hDtor_avoid (hDμ_sub hDμm) (Or.inl (Or.inr hb))
  · -- `H_seam_rad` avoids `v6StepDKbB Qv` along the corridor arc `|θ - θ₀| ≤ δ_arc`:
    intro θ hθ s hb
    rcases hA_mem s (r2bUnitCircle θ) with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hb; obtain ⟨α, t, hα, ht1, ht2, hEq⟩ := hHbox τ (r2bUnitCircle θ)
      rw [hEq] at hb
      exact (hSeamCol r₀ hr₀0 (hr₀le.trans (min_le_right _ _)) α t (r2bUnitCircle θ) hα ht1 ht2).2.2.1
        (Or.inl (Or.inl (Or.inl (Or.inr hb))))
    · dsimp only at hτ; rw [← hτ] at hb; obtain ⟨lam, hl1, _, _, hlmax, hEq⟩ := hR_ray τ (r2bUnitCircle θ)
      rw [hEq] at hb
      have hg_lt : g_cor θ < 2 / 5 := by
        have := hδr (show dist θ θ₀ < δ_raw by
          rw [Real.dist_eq]; linarith [show δ_arc = δ_raw / 2 from rfl, hθ, hδr0])
        rw [hg_zero, Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have hx_le : |lam * (p_in (r2bUnitCircle θ)) 0| ≤ 2 / 5 := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact (mul_le_mul_of_nonneg_right hlmax (abs_nonneg _)).trans hg_lt.le
      exact hCor_bB_at ε₁ hε₁0 hε₁_b _ _ (Or.inl hx_le) hb

/-- Corollary instantiating `bdyV2_stage2_GB_anchor_corridor_data_of_orthoCap` via `R2B_05B3A` when
`S1.T l` is disjoint from `K_ext`. -/
theorem bdyV2_stage2_GB_anchor_corridor_data
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext U_shell : Set M} (hK_cl : IsClosed K_ext) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_ext)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell)
    (hGB_avoid : Disjoint (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGB_shell : (S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ⊆ U_shell) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let K_s2 : Set M := ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
      (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    ∃ (t_anc r_max : ℝ), 0 < t_anc ∧ t_anc < 1 / 4 ∧ 0 < r_max ∧ r_max ≤ 1 / 16 ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_seam_rad : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M))
          (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_seam_rad (0, z) =
            (S2_r1.GB l j').stage.baseMap
              (euc2ProdToEuc4 ((1 - t_anc) • s32cOrthoS1.1, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_seam_rad (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_seam_rad ∪ Set.range D_outer)
            (K_ext ∪ (S1.T l).stage.toThickened.thickening ∪ K_s2) ∧
          Set.range H_seam_rad ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_seam_rad) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_seam_rad (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv) := by
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := fun y hy => by
    rw [S1.stage1_thickening_eq l]; exact Or.inl hy
  have hTor_sub_S1 : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening :=
    fun y hy => by rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
  exact bdyV2_stage2_GB_anchor_corridor_data_of_orthoCap Qv hLift hCorner_pw S1 hKind hExt S2_r1 W3
    hS2_lf l j hK_cl hU_open (hS1_avoid.mono_left hTor_sub_S1) (hTor_sub_S1.trans hS1_shell)
    hGB_avoid hGB_shell
    (r2b_stage1_ortho_meridian_cap_nobB_B Qv hLift hCorner_pw S1 hKind hExt S2_r1 S' l j
      (hK_cl.union (bdyV2_s2_closed_of_lf Qv hLift S1 S2_r1 hS2_lf).1) hU_open
      ((hSph_avoid.union_right (Set.disjoint_iUnion_right.mpr fun m =>
        Set.disjoint_iUnion_right.mpr fun j'' => S'.hDisj_s2Body l m j'')).union_right
        (Set.disjoint_iUnion_right.mpr fun k => hS'_cap l k))
      hSph_shell
      (((hS1_avoid.mono_left hRet_sub_S1).union_right
        (bdyV2_retainedBase_disj_stage2_bodies Qv hLift S1 S2_r1 l)).union_right
        (Set.disjoint_iUnion_right.mpr fun k => W3.toV2.hRetBase_clear_capBdy k l))
      (hRet_sub_S1.trans hS1_shell)
      (fun s v => by
        have hmS1 : (S1.t l).torusMap j (torusThickMap (r2bOrthoPathB s).1.1 (r2bOrthoPathB s).2.1 v.1) ∈
            (S1.T l).stage.toThickened.thickening :=
          hTor_sub_S1 ⟨_, ⟨(r2bOrthoPathB s, v), ⟨r2bOrthoPathB_props.2.2.1 s, trivial⟩, rfl⟩, rfl⟩
        exact ⟨fun hm => hm.elim (Set.disjoint_left.mp hS1_avoid hmS1)
          (bdyV2_orthoPath_disj_s2 Qv hLift S1 S2_r1 l j true s v), hS1_shell hmS1⟩))

end Stage2GAGBAnchorCaps

#print axioms bdyV2GlueHomotopyToDisk_props
#print axioms bdyV2_v6StepDKbB_isClosed
#print axioms bdyV2_s2_closed_of_lf
#print axioms bdyV2_stage2_GA_anchor_cap_nobB_of_orthoCap
#print axioms bdyV2_stage2_GA_anchor_cap_nobB
#print axioms bdyV2_stage2_GB_anchor_corridor_data_of_orthoCap
#print axioms bdyV2_stage2_GB_anchor_corridor_data

end Poincare4DModern.Core
