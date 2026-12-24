import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B2_TopCapFamilyClean4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V2 — Module 01B3: Stage-0 Raw Whitney Discs & Pairwise-Disjoint Collars
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B3_RawWhitneyDiscsAndCollars4D`)

Given the Stage-0 globally cleaned top-cap family `S0 : Sub32Stage0CleanCaps` (`M_B0 := W.M_B`
unchanged, `topCap0 := S0.topCap0`), builds the canonical pair index `Sub32PairIdx S0`, routes
pairwise-disjoint smooth 2D strips on every `W.M_B k` and `S0.topCap0 t` avoiding all double points,
crossings, non-partner intersections, and Whitney-core hits, separates their compact 4D strip unions
into pairwise-disjoint Voronoi collar windows `U_col i` inside the `(1 / 10) * extra05_r2WhitRadius`
shell avoiding `v0Stage4Obs Qv ∪ s32cFullObstacle Qv hLift S1 S2_r1`, and invokes
`R2B_02.r2b_tight_given_strips_whitney` to produce:
- pairwise-disjoint collars `Φ_col i` on `thickening (ρ_c i) parabLensBdry4D`,
- clean `parabSheetF` / `parabSheetG` alignments (`hF_strip_clean`, `hG_strip_clean`,
  `hG_arc_off_B`, `hF_arc_off_T`) ready for BOTH `V0Round2TubedWhitneyFamily` AND
  `03D2B2A.v6attack_collar_sheet_isolation_4d`,
- raw smooth Whitney discs `W_raw i` avoiding `v0Stage4Obs Qv` (including `b_A ∪ b_B`) strictly
  inside the `(1 / 10) * extra05_r2WhitRadius` shell!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff

section SignSwapAndLoopReflect

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Swapping the two 2D maps in `manifoldTransverseSign4D` preserves the sign whenever `α x = β y`. -/
theorem sub32_manifoldTransverseSign4D_swap
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) {x y : Euc 2}
    (hEq : α x = β y) :
    manifoldTransverseSign4D orient β α y x = manifoldTransverseSign4D orient α β x y := by
  unfold manifoldTransverseSign4D
  dsimp only
  rw [← hEq]
  congr 1
  exact transverseSign_swap_4d (chartAt Euc4 (α x) ∘ α) (chartAt Euc4 (α x) ∘ β) x y

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Vertical reflection `z ↦ (z 0, -z 1)` on `ClosedD2`, reversing the upper/lower semicircles of
`whitneySegLoop` while preserving `Set.range D_seg` identically. -/
theorem sub32_reflect_whitneySegLoop
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (D_seg : C(ClosedD2, M))
    (hD_bdy : ∀ z : BoundaryS1, D_seg (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) :
    ∃ D_seg' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_seg' (boundaryS1ToD2 z) =
        whitneySegLoop g f y₁ y₂ x₁ x₂ h₁.symm h₂.symm z) ∧
      Set.range D_seg' = Set.range D_seg := by
  let refl2 : Euc 2 → Euc 2 := fun z => WithLp.toLp 2 ![z 0, -z 1]
  have hrefl_cont : Continuous refl2 := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
  have hrefl_norm : ∀ z : Euc 2, ‖refl2 z‖ = ‖z‖ := fun z => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [refl2, Real.norm_eq_abs]
  have hrefl_invol : ∀ z : Euc 2, refl2 (refl2 z) = z := fun z => by
    ext i; fin_cases i <;> simp [refl2]
  let reflD : C(ClosedD2, ClosedD2) :=
    ⟨fun z => ⟨refl2 z.1, by rw [mem_closedBall_zero_iff, hrefl_norm]; exact mem_closedBall_zero_iff.mp z.2⟩,
     (hrefl_cont.comp continuous_subtype_val).subtype_mk fun z => by
       dsimp only [Function.comp_apply]
       rw [mem_closedBall_zero_iff, hrefl_norm]; exact mem_closedBall_zero_iff.mp z.2⟩
  let D_seg' : C(ClosedD2, M) := D_seg.comp reflD
  have hrange : Set.range D_seg' = Set.range D_seg := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨reflD z, rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨reflD z, ?_⟩
      change D_seg (reflD (reflD z)) = D_seg z
      congr 1; exact Subtype.ext (hrefl_invol z.1)
  refine ⟨D_seg', fun z => ?_, hrange⟩
  let z' : BoundaryS1 :=
    ⟨refl2 z.1, by rw [mem_sphere_zero_iff_norm, hrefl_norm]; exact mem_sphere_zero_iff_norm.mp z.2⟩
  have hD_eval : D_seg' (boundaryS1ToD2 z) = D_seg (boundaryS1ToD2 z') := rfl
  rw [hD_eval, hD_bdy z']
  change (if (0 : ℝ) ≤ -((z : Euc 2) 1) then
      f (closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) _ _)
    else g (closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) _ _)) =
    (if (0 : ℝ) ≤ (z : Euc 2) 1 then
      g (closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) _ _)
    else f (closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) _ _))
  by_cases hz1 : (z : Euc 2) 1 = 0
  · simp only [hz1, neg_zero, le_refl, ↓reduceIte]
    have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz1]
    rcases sq_eq_one_iff.mp h0sq with hpos | hneg
    · have hF : closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2)
          (by linarith) (by linarith) = x₁ := Subtype.ext (by simp [closedD2Seg, hpos])
      have hG : closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2)
          (by linarith) (by linarith) = y₁ := Subtype.ext (by simp [closedD2Seg, hpos])
      rw [hF, hG, h₁]
    · have hF : closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2)
          (by linarith) (by linarith) = x₂ := Subtype.ext (by simp [closedD2Seg, hneg])
      have hG : closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2)
          (by linarith) (by linarith) = y₂ := Subtype.ext (by simp [closedD2Seg, hneg])
      rw [hF, hG, h₂]
  · rcases lt_or_gt_of_ne hz1 with hlt | hgt
    · have h1 : (0 : ℝ) ≤ -((z : Euc 2) 1) := by linarith
      have h2 : ¬ ((0 : ℝ) ≤ (z : Euc 2) 1) := by linarith
      simp [h1, h2]
    · have h1 : ¬ ((0 : ℝ) ≤ -((z : Euc 2) 1)) := by linarith
      have h2 : (0 : ℝ) ≤ (z : Euc 2) 1 := by linarith
      simp [h1, h2]

end SignSwapAndLoopReflect

section Stage0RawWhitney

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical positive-hit pair index for `(W.M_B, S0.topCap0)`: each `i` selects the `+1`-sign
intersection point `p` of `(S0.topCap0 t, W.M_B k)`, pairing it with `(S0.hTop0_pair k t).inv p`. -/
def Sub32PairIdx
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    {W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1}
    (S0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W) : Type :=
  Σ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1),
    {p : {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} //
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1.1 p.1.2.1 = 1}

/-- Stage-0 raw Whitney discs and pairwise-disjoint clean collars, built directly from
`S0 : Sub32Stage0CleanCaps` via `exists_disjoint_2d_strips_in_ball`, `r2b_voronoi_open_sep`, and
`r2b_tight_given_strips_whitney`. Ready for Step C push-down (`S32C_01..05`) and Step D
(`03D2C`). Parameterized by free radii `{η η_branch η_cap η_whit η_r2W}` and `Idx : Type` so
field projections elaborate instantaneously. -/
structure Sub32Stage0RawWhitney
    {η η_branch η_cap η_whit : ControlRadius} (η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : V0Round1WitnessV2Gen η_cap η_whit Qv hLift S1 S2_r1}
    (S0 : Sub32Stage0CleanCaps η_cap η_whit Qv hLift S1 S2_r1 W)
    (Idx : Type) : Type where
  capBIdx : Idx → Qv.Q.S.κ
  topIdx : Idx → Extra05TopCapIdx S2_r1
  uPos : Idx → ClosedD2
  vPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hMeetPos : ∀ i, (S0.topCap0 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i)
  hMeetNeg : ∀ i, (S0.topCap0 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i)
  hInnerPos : ∀ i, ‖(uPos i : Euc 2)‖ < 1 / 2 ∧ ‖(vPos i : Euc 2)‖ < 1 / 2
  hInnerNeg : ∀ i, ‖(uNeg i : Euc 2)‖ < 1 / 2 ∧ ‖(vNeg i : Euc 2)‖ < 1 / 2
  hSignPos : ∀ i, manifoldTransverseSign4D P.orient
    (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
    (uPos i).1 (vPos i).1 = 1
  hSignNeg : ∀ i, manifoldTransverseSign4D P.orient
    (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
    (uNeg i).1 (vNeg i).1 = -1
  hCoverHits : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (S0.topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∃ i : Idx, capBIdx i = k ∧ topIdx i = t ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  hPair_disj : Pairwise fun i j : Idx =>
    capBIdx i = capBIdx j → topIdx i = topIdx j →
      uPos i ≠ uPos j ∧ uPos i ≠ uNeg j ∧ uNeg i ≠ uPos j ∧ uNeg i ≠ uNeg j
  ρ_c : Idx → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc1 : ∀ i, ρ_c i < 1 / 4
  Φ_col : Idx → Euc4 → M
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  φ_F : Idx → (Euc 2 ≃ₜ Euc 2)
  φ_G : Idx → (Euc 2 ≃ₜ Euc 2)
  hφF_cd : ∀ i, ContDiff ℝ ∞ (φ_F i)
  hφF_inv : ∀ i, ContDiff ℝ ∞ (φ_F i).symm
  hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)
  hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm
  δ_strip : Idx → ℝ
  hδs0 : ∀ i, 0 < δ_strip i
  hδs_lt : ∀ i, δ_strip i < ρ_c i / 4
  hφF_pts : ∀ i,
    φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
    φ_F i (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1
  hφG_pts : ∀ i,
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1
  hφF_ball : ∀ i,
    φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hφG_ball : ∀ i,
    φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (W.M_B (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))
  hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (S0.topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  hF_strip_clean : ∀ i k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
    ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    discCoreMap4D (W.M_B k).disc v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      k = capBIdx i ∧ v = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean : ∀ i (t : Extra05TopCapIdx S2_r1) (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
    ∀ t' s : ℝ, |s| ≤ 1 + δ_strip i → |t'| ≤ δ_strip i →
    discCoreMap4D (S0.topCap0 t).disc u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t', s])) →
      t = topIdx i ∧ u = φ_G i (WithLp.toLp 2 ![t', s])
  hG_arc_off_B : ∀ i k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
    ∀ s : ℝ, |s| < 1 →
    discCoreMap4D (W.M_B k).disc v ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))
  hF_arc_off_T : ∀ i (t : Extra05TopCapIdx S2_r1) (u : Euc 2), u ∈ Metric.closedBall (0 : Euc 2) 1 →
    ∀ s : ℝ, |s| < 1 →
    discCoreMap4D (S0.topCap0 t).disc u ≠ Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hCol_bdry_pw : Pairwise fun i j : Idx =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D)
  hCol_clear_v0Obs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (v0Stage4Obs Qv)
  hCol_clear_fullObs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (s32cFullObstacle Qv hLift S1 S2_r1)
  hCol_clear_foreignMB : ∀ i k, k ≠ capBIdx i →
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (Set.range (W.M_B k).disc.core)
  hCol_clear_foreignTop : ∀ i t, t ≠ topIdx i →
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (Set.range (S0.topCap0 t).disc.core)
  hCol_shell : ∀ i, ∀ y ∈ Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D,
    dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
      (1 / 10 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))
  W_raw : ∀ i : Idx,
    FramedWhitneyDiscOnCollar4D r (r2bScaleRadius (1 / 4) (by norm_num) η_r2W)
      (v0Stage4Obs Qv) (ρ_c i) (Φ_col i)
  hRaw_shell : ∀ i, ∀ y ∈ (W_raw i).Ψ_W '' Metric.thickening (W_raw i).r_W parabLens4D,
    dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
      (1 / 10 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))
  hIdx_countable : Countable Idx
  hIdx_fin_per_MB : ∀ k : Qv.Q.S.κ, {i : Idx | capBIdx i = k}.Finite
  hIdx_fin_per_top : ∀ t : Extra05TopCapIdx S2_r1, {i : Idx | topIdx i = t}.Finite
  hAnchor_lf : LocallyFinite fun i : Idx =>
    {y : M | dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) ≤
      (9 / 20 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))}

/-- Helper: every `W.M_B k` avoids `v0Stage4Obs Qv` on `{‖v‖ < 1 / 2}`. -/
private lemma sub32_01b3_MB_half_clear_v0Obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (k : Qv.Q.S.κ) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ < 1 / 2) :
    (W.M_B k).disc.core v ∉ v0Stage4Obs Qv := by
  rintro (((hW | hCol) | hBdy) | hNS)
  · exact Set.disjoint_left.mp (W.M_B k).disc.disjoint_K ((W.M_B k).disc.range_core_subset ⟨v, rfl⟩) hW
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    exact Set.disjoint_left.mp (W.validMB.hOuterCollarCore k m) ⟨v, rfl⟩ (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
    exact Set.disjoint_left.mp (W.hMB_inner_clear_capBdy k m) ⟨v, hv, rfl⟩ hm
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    exact Set.disjoint_left.mp (W.validMB.hInner_clear_neckSlab k m) ⟨v, hv, rfl⟩ hm

/-- Helper: every `W.M_B k` avoids `s32cFullObstacle Qv hLift S1 S2_r1` on `{‖v‖ < 1 / 2}`. -/
private lemma sub32_01b3_MB_half_clear_fullObs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (k : Qv.Q.S.κ) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ < 1 / 2) :
    (W.M_B k).disc.core v ∉ s32cFullObstacle Qv hLift S1 S2_r1 := by
  rintro (((hNoBdy | hT) | hS2) | hWh)
  · exact sub32_01b3_MB_half_clear_v0Obs W k v hv (by
      rcases hNoBdy with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inr h3)
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    rw [S1.stage1_thickening_eq l] at hl
    rcases hl with hRet | hTor
    · exact Set.disjoint_left.mp (W.hRetBase_clear_MB k l) hRet ⟨v, rfl⟩
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hTor_clear_exact k l j) hj (Or.inr ⟨v, rfl⟩)
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hA | hB⟩
    · rcases Set.mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j).1 hj (Or.inr ⟨v, rfl⟩)
    · rcases Set.mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j).2 hj (Or.inr ⟨v, rfl⟩)
  · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
    exact Set.disjoint_left.mp (W.validMB.hWhitneyCore k l) ⟨v, rfl⟩ hl

/-- Helper: every `S0.topCap0 t` avoids `s32cStage1Obstacle Qv hLift S1 S2_r1` on `{‖u‖ < 1 / 2}`. -/
private lemma sub32_01b3_topCap_half_clear_stage1Obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    {W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1}
    (S0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W)
    (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
    (S0.topCap0 t).disc.core u ∉ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  have hmem_open : (S0.topCap0 t).disc.core u ∈ swarmTwoRoundOpenCap (S0.topCap0 t) :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩
  rintro ((hNoBdy | hT) | hS2)
  · exact S0.hTop0_half_clear_v0Obs t u hu (by
      rcases hNoBdy with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inr h3)
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    by_cases hlt : l = t.1
    · rcases t with ⟨k, j, b1, b2, i⟩
      dsimp only at hlt; subst l
      exact Set.disjoint_left.mp (S0.hTop0_ownBranch k j b1 b2 i) hmem_open (Or.inl hl)
    · exact Set.disjoint_left.mp (S0.hTop0_foreignBody t l hlt) ⟨u, rfl⟩ (Or.inl (Or.inl hl))
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hA | hB⟩
    · rcases Set.mem_iUnion.mp hA with ⟨j', hj'⟩
      by_cases hlt : l = t.1
      · rcases t with ⟨k, j, b1, b2, i⟩
        dsimp only at hlt; subst l
        cases b1
        · by_cases hjj : j' = j
          · subst j'; exact Set.disjoint_left.mp (S0.hTop0_ownBranch k j false b2 i) hmem_open (Or.inr hj')
          · exact Set.disjoint_left.mp (S0.hTop0_otherOwn k j false b2 i) ⟨u, rfl⟩
              (Or.inl (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
        · exact Set.disjoint_left.mp (S0.hTop0_otherOwn k j true b2 i) ⟨u, rfl⟩
            (Or.inl (Set.mem_iUnion.mpr ⟨j', hj'⟩))
      · exact Set.disjoint_left.mp (S0.hTop0_foreignBody t l hlt) ⟨u, rfl⟩
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩)))
    · rcases Set.mem_iUnion.mp hB with ⟨j', hj'⟩
      by_cases hlt : l = t.1
      · rcases t with ⟨k, j, b1, b2, i⟩
        dsimp only at hlt; subst l
        cases b1
        · exact Set.disjoint_left.mp (S0.hTop0_otherOwn k j false b2 i) ⟨u, rfl⟩
            (Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩))
        · by_cases hjj : j' = j
          · subst j'; exact Set.disjoint_left.mp (S0.hTop0_ownBranch k j true b2 i) hmem_open (Or.inr hj')
          · exact Set.disjoint_left.mp (S0.hTop0_otherOwn k j true b2 i) ⟨u, rfl⟩
              (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
      · exact Set.disjoint_left.mp (S0.hTop0_foreignBody t l hlt) ⟨u, rfl⟩
          (Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩))

set_option maxHeartbeats 1600000 in
/-- **Stage-0 Raw Whitney Disc & Clean Collar Construction (`sub32_stage0_build_raw_whitney`)**:
Unconditionally builds `Sub32Stage0RawWhitney S0` from any Stage-0 cleaned top-cap bundle
`S0 : Sub32Stage0CleanCaps`! -/
theorem sub32_stage0_build_raw_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W) :
    Nonempty (Sub32Stage0RawWhitney (extra05_r2WhitRadius η_fill) S0 (Sub32PairIdx S0)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  -- 1. Extract local finiteness of `W.M_B` and `S0.topCap0` + pair endpoints.
  obtain ⟨hMB_lf, _, _⟩ :=
    sub32_lf_families Qv hLift S1 S2_r1 W.M_B W.validMB.hSmall (extra05_topCap S2_r1) W.hTop_small
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 => Set.range (S0.topCap0 t).disc.framing :=
    S0.hTop0_lf
  have hWh_lf : LocallyFinite fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.whitney l).core :=
    Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset
  let capBIdx : Sub32PairIdx S0 → Qv.Q.S.κ := fun i => i.1
  let topIdx : Sub32PairIdx S0 → Extra05TopCapIdx S2_r1 := fun i => i.2.1
  let uPos : Sub32PairIdx S0 → ClosedD2 := fun i => i.2.2.1.1.1
  let vPos : Sub32PairIdx S0 → ClosedD2 := fun i => i.2.2.1.1.2
  let uNeg : Sub32PairIdx S0 → ClosedD2 := fun i => ((S0.hTop0_pair i.1 i.2.1).inv i.2.2.1).1.1
  let vNeg : Sub32PairIdx S0 → ClosedD2 := fun i => ((S0.hTop0_pair i.1 i.2.1).inv i.2.2.1).1.2
  have hMeetPos : ∀ i, (S0.topCap0 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i) :=
    fun i => i.2.2.1.2
  have hMeetNeg : ∀ i, (S0.topCap0 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i) :=
    fun i => ((S0.hTop0_pair i.1 i.2.1).inv i.2.2.1).2
  have hInnerPos : ∀ i, ‖(uPos i : Euc 2)‖ < 1 / 2 ∧ ‖(vPos i : Euc 2)‖ < 1 / 2 :=
    fun i => S0.hTop0_hit_inner (capBIdx i) (topIdx i) (uPos i) (vPos i) (hMeetPos i)
  have hInnerNeg : ∀ i, ‖(uNeg i : Euc 2)‖ < 1 / 2 ∧ ‖(vNeg i : Euc 2)‖ < 1 / 2 :=
    fun i => S0.hTop0_hit_inner (capBIdx i) (topIdx i) (uNeg i) (vNeg i) (hMeetNeg i)
  have hSignPos : ∀ i, manifoldTransverseSign4D P.orient
      (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
      (uPos i).1 (vPos i).1 = 1 := fun i => i.2.2.2
  have hSignNeg : ∀ i, manifoldTransverseSign4D P.orient
      (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
      (uNeg i).1 (vNeg i).1 = -1 := fun i => by
    have hop := (S0.hTop0_pair i.1 i.2.1).opposite i.2.2.1
    have h1 := i.2.2.2
    change manifoldTransverseSign4D P.orient (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uNeg i).1 (vNeg i).1 = -1
    rw [hop, h1]
  have hCoverHits : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
      (S0.topCap0 t).disc.core u = (W.M_B k).disc.core v →
        ∃ i : Sub32PairIdx S0, capBIdx i = k ∧ topIdx i = t ∧
          ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i)) := by
    intro k t u v hEq
    let p : {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} := ⟨(u, v), hEq⟩
    have habs : |manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1| = 1 :=
      (S0.hTop0_pair k t).sign_abs p
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with hpos | hneg
    · exact ⟨⟨k, t, ⟨p, hpos⟩⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · let q := (S0.hTop0_pair k t).inv p
      have hq_sgn : manifoldTransverseSign4D P.orient
          (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) q.1.1.1 q.1.2.1 = 1 := by
        have hop := (S0.hTop0_pair k t).opposite p
        change manifoldTransverseSign4D P.orient _ _ q.1.1.1 q.1.2.1 = 1
        rw [hop, hneg]; norm_num
      refine ⟨⟨k, t, ⟨q, hq_sgn⟩⟩, rfl, rfl, Or.inr ?_⟩
      have hinv : (S0.hTop0_pair k t).inv q = p := (S0.hTop0_pair k t).involutive p
      exact ⟨congrArg (fun a => a.1.1) hinv.symm, congrArg (fun a => a.1.2) hinv.symm⟩
  -- Helper: distinct pairs never share endpoints on `W.M_B k` or `S0.topCap0 t`, nor `Pos = Neg`!
  have hvPos_ne_vNeg : ∀ i j : Sub32PairIdx S0, capBIdx i = capBIdx j → vPos i ≠ vNeg j := by
    intro i j hk hvEq
    have hMeet : (S0.topCap0 (topIdx i)).disc.core (uPos i) = (S0.topCap0 (topIdx j)).disc.core (uNeg j) := by
      rw [hMeetPos i, hk, hvEq, ← hMeetNeg j]
    have ht : topIdx i = topIdx j := by
      by_contra hne
      exact S0.hNo_triple_top_top_MB (capBIdx j) (topIdx i) (topIdx j) hne (uPos i) (uNeg j) (vNeg j)
        (by rw [hMeetPos i, hk, hvEq]) (hMeetNeg j)
    have huEq : uPos i = uNeg j := by
      have h1 : (S0.topCap0 (topIdx j)).disc.core (uPos i) = (S0.topCap0 (topIdx j)).disc.core (uNeg j) := by
        have hEq_t : ∀ {t₁ t₂ : Extra05TopCapIdx S2_r1}, t₁ = t₂ →
            (S0.topCap0 t₁).disc.core (uPos i) = (S0.topCap0 t₂).disc.core (uNeg j) →
            (S0.topCap0 t₂).disc.core (uPos i) = (S0.topCap0 t₂).disc.core (uNeg j) := by
          rintro t₁ t₂ rfl h; exact h
        exact hEq_t ht hMeet
      exact S0.hNo_DP_top_on_MB (capBIdx j) (topIdx j) (uNeg j) (vNeg j) (hMeetNeg j) (uPos i) h1
    have hs1 := hSignPos i
    have hs2 := hSignNeg j
    rw [hk, ht, huEq, hvEq] at hs1
    omega
  have hvPos_inj : ∀ i j : Sub32PairIdx S0, capBIdx i = capBIdx j → vPos i = vPos j → i = j := by
    intro i j hk hvEq
    rcases i with ⟨k₁, t₁, ⟨p₁, hs₁⟩⟩
    rcases j with ⟨k₂, t₂, ⟨p₂, hs₂⟩⟩
    dsimp only [capBIdx, vPos] at hk hvEq
    subst hk
    have ht : t₁ = t₂ := by
      by_contra hne
      exact S0.hNo_triple_top_top_MB k₁ t₁ t₂ hne p₁.1.1 p₂.1.1 p₂.1.2
        (by rw [p₁.2, hvEq]) p₂.2
    subst ht
    have huEq : p₁.1.1 = p₂.1.1 :=
      S0.hNo_DP_top_on_MB k₁ t₁ p₂.1.1 p₂.1.2 p₂.2 p₁.1.1 (by rw [p₁.2, hvEq, ← p₂.2])
    have hp : p₁ = p₂ := Subtype.ext (Prod.ext huEq hvEq)
    subst hp; rfl
  have hvNeg_inj : ∀ i j : Sub32PairIdx S0, capBIdx i = capBIdx j → vNeg i = vNeg j → i = j := by
    intro i j hk hvEq
    rcases i with ⟨k₁, t₁, ⟨p₁, hs₁⟩⟩
    rcases j with ⟨k₂, t₂, ⟨p₂, hs₂⟩⟩
    dsimp only [capBIdx, vNeg] at hk hvEq
    subst hk
    let q₁ := (S0.hTop0_pair k₁ t₁).inv p₁
    let q₂ := (S0.hTop0_pair k₁ t₂).inv p₂
    have ht : t₁ = t₂ := by
      by_contra hne
      exact S0.hNo_triple_top_top_MB k₁ t₁ t₂ hne q₁.1.1 q₂.1.1 q₂.1.2
        (by rw [q₁.2, hvEq]) q₂.2
    subst ht
    have huEq : q₁.1.1 = q₂.1.1 :=
      S0.hNo_DP_top_on_MB k₁ t₁ q₂.1.1 q₂.1.2 q₂.2 q₁.1.1 (by rw [q₁.2, hvEq, ← q₂.2])
    have hq : (S0.hTop0_pair k₁ t₁).inv p₁ = (S0.hTop0_pair k₁ t₁).inv p₂ := Subtype.ext (Prod.ext huEq hvEq)
    have hp : p₁ = p₂ := by
      rw [← (S0.hTop0_pair k₁ t₁).involutive p₁, ← (S0.hTop0_pair k₁ t₁).involutive p₂, hq]
    subst hp; rfl
  have huPos_ne_uNeg : ∀ i j : Sub32PairIdx S0, topIdx i = topIdx j → uPos i ≠ uNeg j := by
    intro i j ht huEq
    have hk : capBIdx i = capBIdx j := by
      by_contra hne
      exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uNeg j) (vPos i) (vNeg j)
        (by rw [← huEq, ← ht]; exact hMeetPos i) (hMeetNeg j)
    have hvEq : vPos i = vNeg j := by
      have h1 : (W.M_B (capBIdx j)).disc.core (vPos i) = (W.M_B (capBIdx j)).disc.core (vNeg j) :=
        calc (W.M_B (capBIdx j)).disc.core (vPos i)
            = (W.M_B (capBIdx i)).disc.core (vPos i) := by rw [hk]
          _ = (S0.topCap0 (topIdx i)).disc.core (uPos i) := (hMeetPos i).symm
          _ = (S0.topCap0 (topIdx j)).disc.core (uNeg j) := by rw [ht, huEq]
          _ = (W.M_B (capBIdx j)).disc.core (vNeg j) := hMeetNeg j
      exact S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uNeg j) (vNeg j) (hMeetNeg j) (vPos i) h1
    exact hvPos_ne_vNeg i j hk hvEq
  have huPos_inj : ∀ i j : Sub32PairIdx S0, topIdx i = topIdx j → uPos i = uPos j → i = j := by
    intro i j ht huEq
    have hk : capBIdx i = capBIdx j := by
      by_contra hne
      exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uPos j) (vPos i) (vPos j)
        (by rw [← huEq, ← ht]; exact hMeetPos i) (hMeetPos j)
    have hvEq : vPos i = vPos j := by
      have h1 : (W.M_B (capBIdx j)).disc.core (vPos i) = (W.M_B (capBIdx j)).disc.core (vPos j) :=
        calc (W.M_B (capBIdx j)).disc.core (vPos i)
            = (W.M_B (capBIdx i)).disc.core (vPos i) := by rw [hk]
          _ = (S0.topCap0 (topIdx i)).disc.core (uPos i) := (hMeetPos i).symm
          _ = (S0.topCap0 (topIdx j)).disc.core (uPos j) := by rw [ht, huEq]
          _ = (W.M_B (capBIdx j)).disc.core (vPos j) := hMeetPos j
      exact S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uPos j) (vPos j) (hMeetPos j) (vPos i) h1
    exact hvPos_inj i j hk hvEq
  have huNeg_inj : ∀ i j : Sub32PairIdx S0, topIdx i = topIdx j → uNeg i = uNeg j → i = j := by
    intro i j ht huEq
    have hk : capBIdx i = capBIdx j := by
      by_contra hne
      exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uNeg j) (vNeg i) (vNeg j)
        (by rw [← huEq, ← ht]; exact hMeetNeg i) (hMeetNeg j)
    have hvEq : vNeg i = vNeg j := by
      have h1 : (W.M_B (capBIdx j)).disc.core (vNeg i) = (W.M_B (capBIdx j)).disc.core (vNeg j) :=
        calc (W.M_B (capBIdx j)).disc.core (vNeg i)
            = (W.M_B (capBIdx i)).disc.core (vNeg i) := by rw [hk]
          _ = (S0.topCap0 (topIdx i)).disc.core (uNeg i) := (hMeetNeg i).symm
          _ = (S0.topCap0 (topIdx j)).disc.core (uNeg j) := by rw [ht, huEq]
          _ = (W.M_B (capBIdx j)).disc.core (vNeg j) := hMeetNeg j
      exact S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uNeg j) (vNeg j) (hMeetNeg j) (vNeg i) h1
    exact hvNeg_inj i j hk hvEq
  have hPair_disj : Pairwise fun i j : Sub32PairIdx S0 =>
      capBIdx i = capBIdx j → topIdx i = topIdx j →
        uPos i ≠ uPos j ∧ uPos i ≠ uNeg j ∧ uNeg i ≠ uPos j ∧ uNeg i ≠ uNeg j :=
    fun i j hij _ ht =>
      ⟨fun h => hij (huPos_inj i j ht h), huPos_ne_uNeg i j ht,
       fun h => huPos_ne_uNeg j i ht.symm h.symm, fun h => hij (huNeg_inj i j ht h)⟩
  -- 2. Prove finiteness of pairs per `M_B k` and per `topCap0 t`.
  have hIdx_fin_per_MB : ∀ k : Qv.Q.S.κ, {i : Sub32PairIdx S0 | capBIdx i = k}.Finite := fun k => by
    let ST : Set (Extra05TopCapIdx S2_r1) :=
      {t | (Set.range (S0.topCap0 t).disc.framing ∩ Set.range (W.M_B k).disc.framing).Nonempty}
    have hST_fin : ST.Finite :=
      hTop_lf.finite_nonempty_inter_compact (isCompact_range (W.M_B k).disc.framing.continuous)
    let U : Set (Sub32PairIdx S0) := ⋃ t ∈ ST,
      ⋃ p : {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2},
        {i : Sub32PairIdx S0 | i.1 = k ∧ i.2.1 = t ∧ i.2.2.1.1 = p.1}
    have hU_fin : U.Finite := by
      refine hST_fin.biUnion fun t _ => ?_
      have : Finite {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} :=
        (S0.hTop0_pair k t).finite.to_subtype
      refine Set.finite_iUnion fun p => Set.Subsingleton.finite fun i hi j hj => ?_
      rcases i with ⟨k₁, t₁, ⟨⟨q₁, hq₁⟩, hs₁⟩⟩; rcases j with ⟨k₂, t₂, ⟨⟨q₂, hq₂⟩, hs₂⟩⟩
      rcases hi with ⟨rfl, rfl, h1⟩; rcases hj with ⟨rfl, rfl, h2⟩
      have hq : q₁ = q₂ := h1.trans h2.symm
      subst hq; rfl
    refine hU_fin.subset fun i hi => ?_
    rcases i with ⟨k', t, ⟨p, hs⟩⟩
    dsimp only [capBIdx] at hi; subst hi
    refine Set.mem_biUnion ?_ (Set.mem_iUnion.mpr ⟨p, rfl, rfl, rfl⟩)
    exact ⟨(W.M_B k').disc.core p.1.2, (S0.topCap0 t).disc.range_core_subset ⟨p.1.1, p.2⟩,
      (W.M_B k').disc.range_core_subset ⟨p.1.2, rfl⟩⟩
  have hIdx_fin_per_top : ∀ t : Extra05TopCapIdx S2_r1, {i : Sub32PairIdx S0 | topIdx i = t}.Finite := fun t => by
    let SK : Set Qv.Q.S.κ :=
      {k | (Set.range (W.M_B k).disc.framing ∩ Set.range (S0.topCap0 t).disc.framing).Nonempty}
    have hSK_fin : SK.Finite :=
      hMB_lf.finite_nonempty_inter_compact (isCompact_range (S0.topCap0 t).disc.framing.continuous)
    let U : Set (Sub32PairIdx S0) := ⋃ k ∈ SK,
      ⋃ p : {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2},
        {i : Sub32PairIdx S0 | i.1 = k ∧ i.2.1 = t ∧ i.2.2.1.1 = p.1}
    have hU_fin : U.Finite := by
      refine hSK_fin.biUnion fun k _ => ?_
      have : Finite {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} :=
        (S0.hTop0_pair k t).finite.to_subtype
      refine Set.finite_iUnion fun p => Set.Subsingleton.finite fun i hi j hj => ?_
      rcases i with ⟨k₁, t₁, ⟨⟨q₁, hq₁⟩, hs₁⟩⟩; rcases j with ⟨k₂, t₂, ⟨⟨q₂, hq₂⟩, hs₂⟩⟩
      rcases hi with ⟨rfl, rfl, h1⟩; rcases hj with ⟨rfl, rfl, h2⟩
      have hq : q₁ = q₂ := h1.trans h2.symm
      subst hq; rfl
    refine hU_fin.subset fun i hi => ?_
    rcases i with ⟨k, t', ⟨p, hs⟩⟩
    dsimp only [topIdx] at hi; subst hi
    refine Set.mem_biUnion ?_ (Set.mem_iUnion.mpr ⟨p, rfl, rfl, rfl⟩)
    exact ⟨(W.M_B k).disc.core p.1.2, (W.M_B k).disc.range_core_subset ⟨p.1.2, rfl⟩,
      (S0.topCap0 t').disc.range_core_subset ⟨p.1.1, p.2⟩⟩
  -- 3. Route pairwise-disjoint 2D strips on every `W.M_B k` avoiding `Z_MB k`.
  let Z_MB (k : Qv.Q.S.κ) : Set (Euc 2) :=
    Subtype.val '' (Prod.fst '' (W.M_B k).disc.doublePoints ∪
      ⋃ k' : {k' : Qv.Q.S.κ // k' ≠ k},
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (W.M_B k).disc.core p.1 = (W.M_B k'.1).disc.core p.2})
  have hZMB_fin : ∀ k, (Z_MB k).Finite := fun k => by
    let SK : Set Qv.Q.S.κ :=
      {k' | (Set.range (W.M_B k').disc.framing ∩ Set.range (W.M_B k).disc.framing).Nonempty}
    have hSK_fin : SK.Finite :=
      hMB_lf.finite_nonempty_inter_compact (isCompact_range (W.M_B k).disc.framing.continuous)
    refine (((W.hMB_finDP k).image Prod.fst).union ?_).image Subtype.val
    refine (hSK_fin.biUnion (t := fun k' => if k' = k then ∅ else
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (W.M_B k).disc.core p.1 = (W.M_B k').disc.core p.2})
      fun k' _ => by
        split_ifs with h
        · exact Set.finite_empty
        · exact (W.hMB_finCross k k' (Ne.symm h)).image Prod.fst).subset ?_
    rintro v hv
    rcases Set.mem_iUnion.mp hv with ⟨⟨k', hne⟩, ⟨p, hEq, rfl⟩⟩
    have hk' : k' ∈ SK := ⟨(W.M_B k).disc.core p.1,
      (W.M_B k').disc.range_core_subset ⟨p.2, hEq.symm⟩,
      (W.M_B k).disc.range_core_subset ⟨p.1, rfl⟩⟩
    refine Set.mem_biUnion hk' ?_
    simp only [hne, ↓reduceIte]; exact ⟨p, hEq, rfl⟩
  have hMB_strip_ex : ∀ k : Qv.Q.S.κ,
      ∃ (ΦB : {i : Sub32PairIdx S0 // capBIdx i = k} → (Euc 2 ≃ₜ Euc 2)) (εB : ℝ)
        (KB : {i : Sub32PairIdx S0 // capBIdx i = k} → Set (Euc 2)),
        0 < εB ∧ εB ≤ 1 / 8 ∧
        (∀ a, ContDiff ℝ ∞ (ΦB a)) ∧ (∀ a, ContDiff ℝ ∞ (ΦB a).symm) ∧
        (∀ a, ΦB a (WithLp.toLp 2 ![0, 0]) = (vNeg a.1).1) ∧
        (∀ a, ΦB a (WithLp.toLp 2 ![1, 0]) = (vPos a.1).1) ∧
        (∀ a, IsCompact (KB a)) ∧
        (∀ a, KB a ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ a, Disjoint (KB a) (Z_MB k)) ∧
        Pairwise (fun a b => Disjoint (KB a) (KB b)) ∧
        (∀ a (s : Euc 2), s 0 ∈ Set.Icc (-εB) (1 + εB) → |s 1| ≤ εB → ΦB a s ∈ KB a) := fun k => by
    let S_k : Set (Sub32PairIdx S0) := {i : Sub32PairIdx S0 | capBIdx i = k}
    let m : ℕ := Nat.card S_k
    let e : Fin m ≃ S_k := (hIdx_fin_per_MB k).equivFin.symm
    obtain ⟨Φ, ε, K_s, hε0, hεle, hΦ_cd, hΦ_inv, hΦ0, hΦ1, hK_cpt, hK_ball, hK_Z, hK_pw, hStrip⟩ :=
      exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2) m
        (fun j => (vNeg (e j).1).1) (fun j => (vPos (e j).1).1) (hZMB_fin k)
        (fun j => ⟨mem_ball_zero_iff.mpr (hInnerNeg (e j).1).2, mem_ball_zero_iff.mpr (hInnerPos (e j).1).2⟩)
        (fun j => by
          have hk : capBIdx (e j).1 = k := (e j).2
          constructor
          · rintro ⟨v, hdp | hcr, hvEq⟩
            · rcases hdp with ⟨⟨v₁, v₂⟩, ⟨hne, hEq⟩, rfl⟩
              have hv1 : v₁ = vNeg (e j).1 := Subtype.ext hvEq
              subst hv1
              exact hne (S0.hNo_DP_MB_on_top (capBIdx (e j).1) (topIdx (e j).1) (uNeg (e j).1) (vNeg (e j).1)
                (hMeetNeg (e j).1) v₂ (by rw [hk]; exact hEq.symm)).symm
            · rcases Set.mem_iUnion.mp hcr with ⟨⟨k', hne⟩, ⟨v₁, v₂⟩, hEq, rfl⟩
              have hv1 : v₁ = vNeg (e j).1 := Subtype.ext hvEq
              subst hv1
              exact S0.hNo_triple_top_MB_MB k k' (topIdx (e j).1) hne.symm (uNeg (e j).1) (vNeg (e j).1) v₂
                (by rw [← hk]; exact hMeetNeg (e j).1) ((hMeetNeg (e j).1).trans (by rw [hk]; exact hEq))
          · rintro ⟨v, hdp | hcr, hvEq⟩
            · rcases hdp with ⟨⟨v₁, v₂⟩, ⟨hne, hEq⟩, rfl⟩
              have hv1 : v₁ = vPos (e j).1 := Subtype.ext hvEq
              subst hv1
              exact hne (S0.hNo_DP_MB_on_top (capBIdx (e j).1) (topIdx (e j).1) (uPos (e j).1) (vPos (e j).1)
                (hMeetPos (e j).1) v₂ (by rw [hk]; exact hEq.symm)).symm
            · rcases Set.mem_iUnion.mp hcr with ⟨⟨k', hne⟩, ⟨v₁, v₂⟩, hEq, rfl⟩
              have hv1 : v₁ = vPos (e j).1 := Subtype.ext hvEq
              subst hv1
              exact S0.hNo_triple_top_MB_MB k k' (topIdx (e j).1) hne.symm (uPos (e j).1) (vPos (e j).1) v₂
                (by rw [← hk]; exact hMeetPos (e j).1) ((hMeetPos (e j).1).trans (by rw [hk]; exact hEq)))
        (fun j₁ j₂ h => hvPos_ne_vNeg (e j₂).1 (e j₁).1 ((e j₂).2.trans (e j₁).2.symm) (Subtype.ext h.symm))
        (fun j₁ j₂ hne =>
          ⟨fun h => hne (e.injective (Subtype.ext (hvNeg_inj (e j₁).1 (e j₂).1 ((e j₁).2.trans (e j₂).2.symm) (Subtype.ext h)))),
           fun h => hne (e.injective (Subtype.ext (hvPos_inj (e j₁).1 (e j₂).1 ((e j₁).2.trans (e j₂).2.symm) (Subtype.ext h))))⟩)
    refine ⟨fun a => Φ (e.symm a), ε, fun a => K_s (e.symm a), hε0, hεle,
      fun a => hΦ_cd _, fun a => hΦ_inv _,
      fun a => by simpa using hΦ0 (e.symm a), fun a => by simpa using hΦ1 (e.symm a),
      fun a => hK_cpt _, fun a => hK_ball _, fun a => hK_Z _,
      fun a b hab => hK_pw (fun h => hab (e.symm.injective h)),
      fun a s hs0 hs1 => hStrip (e.symm a) s hs0 hs1⟩
  choose ΦB_raw εB_raw KB_raw hεB0 hεBle hΦB_cd hΦB_inv hΦB0 hΦB1 hKB_cpt hKB_ball hKB_Z hKB_pw hStripB using hMB_strip_ex
  -- 4. Route pairwise-disjoint 2D strips on every `S0.topCap0 t` avoiding `Z_top t` (including `Qv.Q.S.whitney` hits!).
  let Z_top (t : Extra05TopCapIdx S2_r1) : Set (Euc 2) :=
    Subtype.val '' (Prod.fst '' (S0.topCap0 t).disc.doublePoints ∪
      (⋃ t' : {t' : Extra05TopCapIdx S2_r1 // t' ≠ t},
        Prod.fst '' {p : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core p.1 = (S0.topCap0 t'.1).disc.core p.2}) ∪
      (⋃ l : Qv.Q.S.κ,
        {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 ∧ (S0.topCap0 t).disc.core u ∈ Set.range (Qv.Q.S.whitney l).core}))
  have hZtop_fin : ∀ t, (Z_top t).Finite := fun t => by
    let ST : Set (Extra05TopCapIdx S2_r1) :=
      {t' | (Set.range (S0.topCap0 t').disc.framing ∩ Set.range (S0.topCap0 t).disc.framing).Nonempty}
    have hST_fin : ST.Finite :=
      hTop_lf.finite_nonempty_inter_compact (isCompact_range (S0.topCap0 t).disc.framing.continuous)
    let SW : Set Qv.Q.S.κ :=
      {l | (Set.range (Qv.Q.S.whitney l).core ∩ Set.range (S0.topCap0 t).disc.framing).Nonempty}
    have hSW_fin : SW.Finite :=
      hWh_lf.finite_nonempty_inter_compact (isCompact_range (S0.topCap0 t).disc.framing.continuous)
    refine ((((S0.hTop0_finDP t).image Prod.fst).union ?_).union ?_).image Subtype.val
    · refine (hST_fin.biUnion (t := fun t' => if t' = t then ∅ else
          Prod.fst '' {p : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core p.1 = (S0.topCap0 t').disc.core p.2})
        fun t' _ => by
          split_ifs with h
          · exact Set.finite_empty
          · exact (S0.hTop0_finCross t t' (Ne.symm h)).image Prod.fst).subset ?_
      rintro u hu
      rcases Set.mem_iUnion.mp hu with ⟨⟨t', hne⟩, ⟨p, hEq, rfl⟩⟩
      have ht' : t' ∈ ST := ⟨(S0.topCap0 t).disc.core p.1,
        (S0.topCap0 t').disc.range_core_subset ⟨p.2, hEq.symm⟩,
        (S0.topCap0 t).disc.range_core_subset ⟨p.1, rfl⟩⟩
      refine Set.mem_biUnion ht' ?_
      simp only [hne, ↓reduceIte]; exact ⟨p, hEq, rfl⟩
    · refine (hSW_fin.biUnion fun l _ => S0.hTop0_finWhitney_half t l).subset ?_
      rintro u hu
      rcases Set.mem_iUnion.mp hu with ⟨l, hu_lt, hmemW⟩
      have hl : l ∈ SW := ⟨(S0.topCap0 t).disc.core u, hmemW, (S0.topCap0 t).disc.range_core_subset ⟨u, rfl⟩⟩
      exact Set.mem_biUnion hl ⟨hu_lt, hmemW⟩
  have hTop_strip_ex : ∀ t : Extra05TopCapIdx S2_r1,
      ∃ (ΦA : {i : Sub32PairIdx S0 // topIdx i = t} → (Euc 2 ≃ₜ Euc 2)) (εA : ℝ)
        (KA : {i : Sub32PairIdx S0 // topIdx i = t} → Set (Euc 2)),
        0 < εA ∧ εA ≤ 1 / 8 ∧
        (∀ a, ContDiff ℝ ∞ (ΦA a)) ∧ (∀ a, ContDiff ℝ ∞ (ΦA a).symm) ∧
        (∀ a, ΦA a (WithLp.toLp 2 ![0, 0]) = (uNeg a.1).1) ∧
        (∀ a, ΦA a (WithLp.toLp 2 ![1, 0]) = (uPos a.1).1) ∧
        (∀ a, IsCompact (KA a)) ∧
        (∀ a, KA a ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ a, Disjoint (KA a) (Z_top t)) ∧
        Pairwise (fun a b => Disjoint (KA a) (KA b)) ∧
        (∀ a (s : Euc 2), s 0 ∈ Set.Icc (-εA) (1 + εA) → |s 1| ≤ εA → ΦA a s ∈ KA a) := fun t => by
    let S_t : Set (Sub32PairIdx S0) := {i : Sub32PairIdx S0 | topIdx i = t}
    let m : ℕ := Nat.card S_t
    let e : Fin m ≃ S_t := (hIdx_fin_per_top t).equivFin.symm
    obtain ⟨Φ, ε, K_s, hε0, hεle, hΦ_cd, hΦ_inv, hΦ0, hΦ1, hK_cpt, hK_ball, hK_Z, hK_pw, hStrip⟩ :=
      exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2) m
        (fun j => (uNeg (e j).1).1) (fun j => (uPos (e j).1).1) (hZtop_fin t)
        (fun j => ⟨mem_ball_zero_iff.mpr (hInnerNeg (e j).1).1, mem_ball_zero_iff.mpr (hInnerPos (e j).1).1⟩)
        (fun j => by
          have ht : topIdx (e j).1 = t := (e j).2
          constructor
          · rintro ⟨u, (hdp | hcr) | hwh, huEq⟩
            · rcases hdp with ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩
              have hu1 : u₁ = uNeg (e j).1 := Subtype.ext huEq
              subst hu1
              exact hne (S0.hNo_DP_top_on_MB (capBIdx (e j).1) (topIdx (e j).1) (uNeg (e j).1) (vNeg (e j).1)
                (hMeetNeg (e j).1) u₂ (by rw [ht]; exact hEq.symm)).symm
            · rcases Set.mem_iUnion.mp hcr with ⟨⟨t', hne⟩, ⟨u₁, u₂⟩, hEq, rfl⟩
              have hu1 : u₁ = uNeg (e j).1 := Subtype.ext huEq
              subst hu1
              exact S0.hNo_triple_top_top_MB (capBIdx (e j).1) t t' hne.symm (uNeg (e j).1) u₂ (vNeg (e j).1)
                (by rw [← ht]; exact hMeetNeg (e j).1) (by rw [← hEq, ← ht]; exact hMeetNeg (e j).1)
            · rcases Set.mem_iUnion.mp hwh with ⟨l, _, hmemW⟩
              have hu1 : u = uNeg (e j).1 := Subtype.ext huEq
              subst hu1
              rw [← ht, hMeetNeg (e j).1] at hmemW
              exact Set.disjoint_left.mp (W.validMB.hWhitneyCore (capBIdx (e j).1) l) ⟨vNeg (e j).1, rfl⟩ hmemW
          · rintro ⟨u, (hdp | hcr) | hwh, huEq⟩
            · rcases hdp with ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩
              have hu1 : u₁ = uPos (e j).1 := Subtype.ext huEq
              subst hu1
              exact hne (S0.hNo_DP_top_on_MB (capBIdx (e j).1) (topIdx (e j).1) (uPos (e j).1) (vPos (e j).1)
                (hMeetPos (e j).1) u₂ (by rw [ht]; exact hEq.symm)).symm
            · rcases Set.mem_iUnion.mp hcr with ⟨⟨t', hne⟩, ⟨u₁, u₂⟩, hEq, rfl⟩
              have hu1 : u₁ = uPos (e j).1 := Subtype.ext huEq
              subst hu1
              exact S0.hNo_triple_top_top_MB (capBIdx (e j).1) t t' hne.symm (uPos (e j).1) u₂ (vPos (e j).1)
                (by rw [← ht]; exact hMeetPos (e j).1) (by rw [← hEq, ← ht]; exact hMeetPos (e j).1)
            · rcases Set.mem_iUnion.mp hwh with ⟨l, _, hmemW⟩
              have hu1 : u = uPos (e j).1 := Subtype.ext huEq
              subst hu1
              rw [← ht, hMeetPos (e j).1] at hmemW
              exact Set.disjoint_left.mp (W.validMB.hWhitneyCore (capBIdx (e j).1) l) ⟨vPos (e j).1, rfl⟩ hmemW)
        (fun j₁ j₂ h => huPos_ne_uNeg (e j₂).1 (e j₁).1 ((e j₂).2.trans (e j₁).2.symm) (Subtype.ext h.symm))
        (fun j₁ j₂ hne =>
          ⟨fun h => hne (e.injective (Subtype.ext (huNeg_inj (e j₁).1 (e j₂).1 ((e j₁).2.trans (e j₂).2.symm) (Subtype.ext h)))),
           fun h => hne (e.injective (Subtype.ext (huPos_inj (e j₁).1 (e j₂).1 ((e j₁).2.trans (e j₂).2.symm) (Subtype.ext h))))⟩)
    refine ⟨fun a => Φ (e.symm a), ε, fun a => K_s (e.symm a), hε0, hεle,
      fun a => hΦ_cd _, fun a => hΦ_inv _,
      fun a => by simpa using hΦ0 (e.symm a), fun a => by simpa using hΦ1 (e.symm a),
      fun a => hK_cpt _, fun a => hK_ball _, fun a => hK_Z _,
      fun a b hab => hK_pw (fun h => hab (e.symm.injective h)),
      fun a s hs0 hs1 => hStrip (e.symm a) s hs0 hs1⟩
  choose ΦA_raw εA_raw KA_raw hεA0 hεAle hΦA_cd hΦA_inv hΦA0 hΦA1 hKA_cpt hKA_ball hKA_Z hKA_pw hStripA using hTop_strip_ex
  -- 5. Per-pair compact strips `KB_of i`, `KA_of i` and enriched forbidden sets `Z_B_for i`, `Z_A_for i`!
  let ΦB_of (i : Sub32PairIdx S0) : Euc 2 ≃ₜ Euc 2 := ΦB_raw (capBIdx i) ⟨i, rfl⟩
  let ΦA_of (i : Sub32PairIdx S0) : Euc 2 ≃ₜ Euc 2 := ΦA_raw (topIdx i) ⟨i, rfl⟩
  let KB_of (i : Sub32PairIdx S0) : Set (Euc 2) := KB_raw (capBIdx i) ⟨i, rfl⟩
  let KA_of (i : Sub32PairIdx S0) : Set (Euc 2) := KA_raw (topIdx i) ⟨i, rfl⟩
  let Z_B_for (i : Sub32PairIdx S0) : Set (Euc 2) :=
    Z_MB (capBIdx i) ∪
      {v : Euc 2 | v ∈ Metric.ball (0 : Euc 2) (1 / 2) ∧ v ≠ (vPos i).1 ∧ v ≠ (vNeg i).1 ∧
        ∃ t' : Extra05TopCapIdx S2_r1, ∃ u : ClosedD2,
          discCoreMap4D (W.M_B (capBIdx i)).disc v = (S0.topCap0 t').disc.core u}
  let Z_A_for (i : Sub32PairIdx S0) : Set (Euc 2) :=
    Z_top (topIdx i) ∪
      {u : Euc 2 | u ∈ Metric.ball (0 : Euc 2) (1 / 2) ∧ u ≠ (uPos i).1 ∧ u ≠ (uNeg i).1 ∧
        ∃ k' : Qv.Q.S.κ, ∃ v : ClosedD2,
          discCoreMap4D (S0.topCap0 (topIdx i)).disc u = (W.M_B k').disc.core v}
  have hKB_disj_ZB : ∀ i, Disjoint (KB_of i) (Z_B_for i) := fun i => by
    rw [Set.disjoint_left]
    rintro v hv (hZ | ⟨hv_ball, hvP, hvN, t', u, hEq⟩)
    · exact Set.disjoint_left.mp (hKB_Z (capBIdx i) ⟨i, rfl⟩) hv hZ
    · let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv_ball).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 t').disc.core u = (W.M_B (capBIdx i)).disc.core vD := by
        rw [← discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc vD]; exact hEq.symm
      obtain ⟨j, hjk, _, ⟨rfl, hvj⟩ | ⟨rfl, hvj⟩⟩ := hCoverHits (capBIdx i) t' u vD hEq'
      · have hij : j ≠ i := fun h => hvP (by subst h; exact congrArg Subtype.val hvj)
        have hv_in_j : v ∈ KB_raw (capBIdx i) ⟨j, hjk⟩ := by
          have : v = (vPos j).1 := congrArg Subtype.val hvj
          rw [this, ← hΦB1 (capBIdx i) ⟨j, hjk⟩]
          exact hStripB (capBIdx i) ⟨j, hjk⟩ (WithLp.toLp 2 ![1, 0])
            ⟨by simp; linarith [hεB0 (capBIdx i)], by simp; linarith [hεB0 (capBIdx i)]⟩
            (by simpa using (hεB0 (capBIdx i)).le)
        exact Set.disjoint_left.mp (hKB_pw (capBIdx i) (show (⟨i, rfl⟩ : {a // capBIdx a = capBIdx i}) ≠ ⟨j, hjk⟩ from
          fun h => hij (congrArg Subtype.val h).symm)) hv hv_in_j
      · have hij : j ≠ i := fun h => hvN (by subst h; exact congrArg Subtype.val hvj)
        have hv_in_j : v ∈ KB_raw (capBIdx i) ⟨j, hjk⟩ := by
          have : v = (vNeg j).1 := congrArg Subtype.val hvj
          rw [this, ← hΦB0 (capBIdx i) ⟨j, hjk⟩]
          exact hStripB (capBIdx i) ⟨j, hjk⟩ (WithLp.toLp 2 ![0, 0])
            ⟨by simp; linarith [hεB0 (capBIdx i)], by simp; linarith [hεB0 (capBIdx i)]⟩
            (by simpa using (hεB0 (capBIdx i)).le)
        exact Set.disjoint_left.mp (hKB_pw (capBIdx i) (show (⟨i, rfl⟩ : {a // capBIdx a = capBIdx i}) ≠ ⟨j, hjk⟩ from
          fun h => hij (congrArg Subtype.val h).symm)) hv hv_in_j
  have hKA_disj_ZA : ∀ i, Disjoint (KA_of i) (Z_A_for i) := fun i => by
    rw [Set.disjoint_left]
    rintro u hu (hZ | ⟨hu_ball, huP, huN, k', v, hEq⟩)
    · exact Set.disjoint_left.mp (hKA_Z (topIdx i) ⟨i, rfl⟩) hu hZ
    · let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu_ball).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 (topIdx i)).disc.core uD = (W.M_B k').disc.core v := by
        rw [← discCoreMap4D_eq_core (S0.topCap0 (topIdx i)).disc uD]; exact hEq
      obtain ⟨j, _, hjt, ⟨huj, rfl⟩ | ⟨huj, rfl⟩⟩ := hCoverHits k' (topIdx i) uD v hEq'
      · have hij : j ≠ i := fun h => huP (by subst h; exact congrArg Subtype.val huj)
        have hu_in_j : u ∈ KA_raw (topIdx i) ⟨j, hjt⟩ := by
          have : u = (uPos j).1 := congrArg Subtype.val huj
          rw [this, ← hΦA1 (topIdx i) ⟨j, hjt⟩]
          exact hStripA (topIdx i) ⟨j, hjt⟩ (WithLp.toLp 2 ![1, 0])
            ⟨by simp; linarith [hεA0 (topIdx i)], by simp; linarith [hεA0 (topIdx i)]⟩
            (by simpa using (hεA0 (topIdx i)).le)
        exact Set.disjoint_left.mp (hKA_pw (topIdx i) (show (⟨i, rfl⟩ : {a // topIdx a = topIdx i}) ≠ ⟨j, hjt⟩ from
          fun h => hij (congrArg Subtype.val h).symm)) hu hu_in_j
      · have hij : j ≠ i := fun h => huN (by subst h; exact congrArg Subtype.val huj)
        have hu_in_j : u ∈ KA_raw (topIdx i) ⟨j, hjt⟩ := by
          have : u = (uNeg j).1 := congrArg Subtype.val huj
          rw [this, ← hΦA0 (topIdx i) ⟨j, hjt⟩]
          exact hStripA (topIdx i) ⟨j, hjt⟩ (WithLp.toLp 2 ![0, 0])
            ⟨by simp; linarith [hεA0 (topIdx i)], by simp; linarith [hεA0 (topIdx i)]⟩
            (by simpa using (hεA0 (topIdx i)).le)
        exact Set.disjoint_left.mp (hKA_pw (topIdx i) (show (⟨i, rfl⟩ : {a // topIdx a = topIdx i}) ≠ ⟨j, hjt⟩ from
          fun h => hij (congrArg Subtype.val h).symm)) hu hu_in_j
  -- 6. Compact 4D strip unions `K_strip i` + Voronoi separation `V_vor i` + open collar windows `U_col i`!
  let K_strip (i : Sub32PairIdx S0) : Set M :=
    (discCoreMap4D (W.M_B (capBIdx i)).disc '' KB_of i) ∪
    (discCoreMap4D (S0.topCap0 (topIdx i)).disc '' KA_of i)
  have hB_core_cont : ∀ k, Continuous (discCoreMap4D (W.M_B k).disc) := fun k =>
    ((W.M_B k).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
  have hA_core_cont : ∀ t, Continuous (discCoreMap4D (S0.topCap0 t).disc) := fun t =>
    ((S0.topCap0 t).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
  have hKstrip_cpt : ∀ i, IsCompact (K_strip i) := fun i =>
    ((hKB_cpt (capBIdx i) ⟨i, rfl⟩).image (hB_core_cont (capBIdx i))).union
      ((hKA_cpt (topIdx i) ⟨i, rfl⟩).image (hA_core_cont (topIdx i)))
  have hKstrip_ne : ∀ i, (K_strip i).Nonempty := fun i => by
    refine ⟨(W.M_B (capBIdx i)).disc.core (vPos i), Or.inl ⟨(vPos i).1, ?_, discCoreMap4D_eq_core _ _⟩⟩
    rw [← hΦB1 (capBIdx i) ⟨i, rfl⟩]
    exact hStripB (capBIdx i) ⟨i, rfl⟩ (WithLp.toLp 2 ![1, 0])
      ⟨by simp; linarith [hεB0 (capBIdx i)], by simp; linarith [hεB0 (capBIdx i)]⟩
      (by simpa using (hεB0 (capBIdx i)).le)
  have hKstrip_pw : Pairwise fun i j : Sub32PairIdx S0 => Disjoint (K_strip i) (K_strip j) := by
    intro i j hij
    have hEqMB : ∀ {k₁ k₂ : Qv.Q.S.κ} (_ : k₁ = k₂) {v₁ v₂ : ClosedD2} {z : M},
        (W.M_B k₁).disc.core v₁ = z → z = (W.M_B k₂).disc.core v₂ →
        (W.M_B k₂).disc.core v₁ = (W.M_B k₂).disc.core v₂ := by
      rintro k₁ k₂ rfl v₁ v₂ z h1 h2; exact h1.trans h2
    rw [Set.disjoint_left]
    rintro y (⟨v₁, hv₁, rfl⟩ | ⟨u₁, hu₁, rfl⟩) (⟨v₂, hv₂, hEq⟩ | ⟨u₂, hu₂, hEq⟩)
    · have hv1_b : v₁ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKB_ball (capBIdx i) ⟨i, rfl⟩ hv₁
      have hv2_b : v₂ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKB_ball (capBIdx j) ⟨j, rfl⟩ hv₂
      let v1D : ClosedD2 := ⟨v₁, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv1_b).le.trans (by norm_num))⟩
      let v2D : ClosedD2 := ⟨v₂, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv2_b).le.trans (by norm_num))⟩
      have hEq' : (W.M_B (capBIdx i)).disc.core v1D = (W.M_B (capBIdx j)).disc.core v2D := by
        rw [← discCoreMap4D_eq_core _ v1D, ← discCoreMap4D_eq_core _ v2D]; exact hEq.symm
      by_cases hk : capBIdx i = capBIdx j
      · have hEqk : (W.M_B (capBIdx i)).disc.core v1D = (W.M_B (capBIdx i)).disc.core v2D := by rwa [← hk] at hEq'
        by_cases hv : v₁ = v₂
        · subst hv
          have hv2_cast : v₁ ∈ KB_raw (capBIdx i) ⟨j, hk.symm⟩ := by
            have hKB_eq : ∀ {k₁ : Qv.Q.S.κ} (h : k₁ = capBIdx j),
                KB_raw k₁ ⟨j, h.symm⟩ = KB_raw (capBIdx j) ⟨j, rfl⟩ := by
              rintro _ rfl; rfl
            rw [hKB_eq hk]; exact hv₂
          exact Set.disjoint_left.mp
            (hKB_pw (capBIdx i) (show (⟨i, rfl⟩ : {a // capBIdx a = capBIdx i}) ≠ ⟨j, hk.symm⟩ from
              fun h => hij (congrArg Subtype.val h)))
            hv₁ hv2_cast
        · exact Set.disjoint_left.mp (hKB_Z (capBIdx i) ⟨i, rfl⟩) hv₁
            ⟨v1D, Or.inl ⟨(v1D, v2D), ⟨fun h => hv (congrArg Subtype.val h), hEqk⟩, rfl⟩, rfl⟩
      · exact Set.disjoint_left.mp (hKB_Z (capBIdx i) ⟨i, rfl⟩) hv₁
          ⟨v1D, Or.inr (Set.mem_iUnion.mpr ⟨⟨capBIdx j, Ne.symm hk⟩, (v1D, v2D), hEq', rfl⟩), rfl⟩
    · have hv1_b : v₁ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKB_ball (capBIdx i) ⟨i, rfl⟩ hv₁
      have hu2_b : u₂ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKA_ball (topIdx j) ⟨j, rfl⟩ hu₂
      let v1D : ClosedD2 := ⟨v₁, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv1_b).le.trans (by norm_num))⟩
      let u2D : ClosedD2 := ⟨u₂, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu2_b).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 (topIdx j)).disc.core u2D = (W.M_B (capBIdx i)).disc.core v1D := by
        rw [← discCoreMap4D_eq_core _ u2D, ← discCoreMap4D_eq_core _ v1D]; exact hEq
      have hv1_end : v₁ = (vPos i).1 ∨ v₁ = (vNeg i).1 := by
        by_contra hnot; push Not at hnot
        exact Set.disjoint_left.mp (hKB_disj_ZB i) hv₁
          (Or.inr ⟨hv1_b, hnot.1, hnot.2, topIdx j, u2D, by rw [discCoreMap4D_eq_core _ v1D]; exact hEq'.symm⟩)
      have hu2_end : u₂ = (uPos j).1 ∨ u₂ = (uNeg j).1 := by
        by_contra hnot; push Not at hnot
        exact Set.disjoint_left.mp (hKA_disj_ZA j) hu₂
          (Or.inr ⟨hu2_b, hnot.1, hnot.2, capBIdx i, v1D, by rw [discCoreMap4D_eq_core _ u2D]; exact hEq'⟩)
      rcases hv1_end with hv1E | hv1E <;> rcases hu2_end with hu2E | hu2E
      · have hvD : v1D = vPos i := Subtype.ext hv1E
        have huD : u2D = uPos j := Subtype.ext hu2E
        rw [hvD, huD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uPos j) (vPos i) (vPos j)
            hEq' (hMeetPos j)
        have hvP : vPos i = vPos j :=
          S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uPos j) (vPos j) (hMeetPos j) (vPos i)
            (hEqMB hk hEq'.symm (hMeetPos j))
        exact hij (hvPos_inj i j hk hvP)
      · have hvD : v1D = vPos i := Subtype.ext hv1E
        have huD : u2D = uNeg j := Subtype.ext hu2E
        rw [hvD, huD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uNeg j) (vPos i) (vNeg j)
            hEq' (hMeetNeg j)
        have hvPN : vPos i = vNeg j :=
          S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uNeg j) (vNeg j) (hMeetNeg j) (vPos i)
            (hEqMB hk hEq'.symm (hMeetNeg j))
        exact hvPos_ne_vNeg i j hk hvPN
      · have hvD : v1D = vNeg i := Subtype.ext hv1E
        have huD : u2D = uPos j := Subtype.ext hu2E
        rw [hvD, huD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uPos j) (vNeg i) (vPos j)
            hEq' (hMeetPos j)
        have hvNP : vPos j = vNeg i :=
          (S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uPos j) (vPos j) (hMeetPos j) (vNeg i)
            (hEqMB hk hEq'.symm (hMeetPos j))).symm
        exact hvPos_ne_vNeg j i hk.symm hvNP
      · have hvD : v1D = vNeg i := Subtype.ext hv1E
        have huD : u2D = uNeg j := Subtype.ext hu2E
        rw [hvD, huD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx j) hne (uNeg j) (vNeg i) (vNeg j)
            hEq' (hMeetNeg j)
        have hvN : vNeg i = vNeg j :=
          S0.hNo_DP_MB_on_top (capBIdx j) (topIdx j) (uNeg j) (vNeg j) (hMeetNeg j) (vNeg i)
            (hEqMB hk hEq'.symm (hMeetNeg j))
        exact hij (hvNeg_inj i j hk hvN)
    · have hu1_b : u₁ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKA_ball (topIdx i) ⟨i, rfl⟩ hu₁
      have hv2_b : v₂ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKB_ball (capBIdx j) ⟨j, rfl⟩ hv₂
      let u1D : ClosedD2 := ⟨u₁, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu1_b).le.trans (by norm_num))⟩
      let v2D : ClosedD2 := ⟨v₂, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv2_b).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 (topIdx i)).disc.core u1D = (W.M_B (capBIdx j)).disc.core v2D := by
        rw [← discCoreMap4D_eq_core _ u1D, ← discCoreMap4D_eq_core _ v2D]; exact hEq.symm
      have hu1_end : u₁ = (uPos i).1 ∨ u₁ = (uNeg i).1 := by
        by_contra hnot; push Not at hnot
        exact Set.disjoint_left.mp (hKA_disj_ZA i) hu₁
          (Or.inr ⟨hu1_b, hnot.1, hnot.2, capBIdx j, v2D, by rw [discCoreMap4D_eq_core _ u1D]; exact hEq'⟩)
      have hv2_end : v₂ = (vPos j).1 ∨ v₂ = (vNeg j).1 := by
        by_contra hnot; push Not at hnot
        exact Set.disjoint_left.mp (hKB_disj_ZB j) hv₂
          (Or.inr ⟨hv2_b, hnot.1, hnot.2, topIdx i, u1D, by rw [discCoreMap4D_eq_core _ v2D]; exact hEq'.symm⟩)
      rcases hu1_end with hu1E | hu1E <;> rcases hv2_end with hv2E | hv2E
      · have huD : u1D = uPos i := Subtype.ext hu1E
        have hvD : v2D = vPos j := Subtype.ext hv2E
        rw [huD, hvD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne (uPos i) (vPos i) (vPos j)
            (hMeetPos i) hEq'
        have hvP : vPos i = vPos j :=
          S0.hNo_DP_MB_on_top (capBIdx j) (topIdx i) (uPos i) (vPos j) hEq' (vPos i)
            (hEqMB hk (hMeetPos i).symm hEq')
        exact hij (hvPos_inj i j hk hvP)
      · have huD : u1D = uPos i := Subtype.ext hu1E
        have hvD : v2D = vNeg j := Subtype.ext hv2E
        rw [huD, hvD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne (uPos i) (vPos i) (vNeg j)
            (hMeetPos i) hEq'
        have hvPN : vPos i = vNeg j :=
          S0.hNo_DP_MB_on_top (capBIdx j) (topIdx i) (uPos i) (vNeg j) hEq' (vPos i)
            (hEqMB hk (hMeetPos i).symm hEq')
        exact hvPos_ne_vNeg i j hk hvPN
      · have huD : u1D = uNeg i := Subtype.ext hu1E
        have hvD : v2D = vPos j := Subtype.ext hv2E
        rw [huD, hvD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne (uNeg i) (vNeg i) (vPos j)
            (hMeetNeg i) hEq'
        have hvNP : vPos j = vNeg i :=
          (S0.hNo_DP_MB_on_top (capBIdx j) (topIdx i) (uNeg i) (vPos j) hEq' (vNeg i)
            (hEqMB hk (hMeetNeg i).symm hEq')).symm
        exact hvPos_ne_vNeg j i hk.symm hvNP
      · have huD : u1D = uNeg i := Subtype.ext hu1E
        have hvD : v2D = vNeg j := Subtype.ext hv2E
        rw [huD, hvD] at hEq'
        have hk : capBIdx i = capBIdx j := by
          by_contra hne
          exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne (uNeg i) (vNeg i) (vNeg j)
            (hMeetNeg i) hEq'
        have hvN : vNeg i = vNeg j :=
          S0.hNo_DP_MB_on_top (capBIdx j) (topIdx i) (uNeg i) (vNeg j) hEq' (vNeg i)
            (hEqMB hk (hMeetNeg i).symm hEq')
        exact hij (hvNeg_inj i j hk hvN)
    · have hu1_b : u₁ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKA_ball (topIdx i) ⟨i, rfl⟩ hu₁
      have hu2_b : u₂ ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKA_ball (topIdx j) ⟨j, rfl⟩ hu₂
      let u1D : ClosedD2 := ⟨u₁, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu1_b).le.trans (by norm_num))⟩
      let u2D : ClosedD2 := ⟨u₂, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu2_b).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 (topIdx i)).disc.core u1D = (S0.topCap0 (topIdx j)).disc.core u2D := by
        rw [← discCoreMap4D_eq_core _ u1D, ← discCoreMap4D_eq_core _ u2D]; exact hEq.symm
      by_cases ht : topIdx i = topIdx j
      · have hEqt : (S0.topCap0 (topIdx i)).disc.core u1D = (S0.topCap0 (topIdx i)).disc.core u2D := by rwa [← ht] at hEq'
        by_cases hu : u₁ = u₂
        · subst hu
          have hu2_cast : u₁ ∈ KA_raw (topIdx i) ⟨j, ht.symm⟩ := by
            have hKA_eq : ∀ {t₁ : Extra05TopCapIdx S2_r1} (h : t₁ = topIdx j),
                KA_raw t₁ ⟨j, h.symm⟩ = KA_raw (topIdx j) ⟨j, rfl⟩ := by
              rintro _ rfl; rfl
            rw [hKA_eq ht]; exact hu₂
          exact Set.disjoint_left.mp
            (hKA_pw (topIdx i) (show (⟨i, rfl⟩ : {a // topIdx a = topIdx i}) ≠ ⟨j, ht.symm⟩ from
              fun h => hij (congrArg Subtype.val h)))
            hu₁ hu2_cast
        · exact Set.disjoint_left.mp (hKA_Z (topIdx i) ⟨i, rfl⟩) hu₁
            ⟨u1D, Or.inl (Or.inl ⟨(u1D, u2D), ⟨fun h => hu (congrArg Subtype.val h), hEqt⟩, rfl⟩), rfl⟩
      · exact Set.disjoint_left.mp (hKA_Z (topIdx i) ⟨i, rfl⟩) hu₁
          ⟨u1D, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨topIdx j, Ne.symm ht⟩, (u1D, u2D), hEq', rfl⟩)), rfl⟩
  have hKstrip_lf : LocallyFinite K_strip := fun x => by
    obtain ⟨U₁, hU1_nhds, hU1_fin⟩ := hMB_lf x
    obtain ⟨U₂, hU2_nhds, hU2_fin⟩ := hTop_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU1_nhds hU2_nhds, ?_⟩
    have hsub : {i : Sub32PairIdx S0 | (K_strip i ∩ (U₁ ∩ U₂)).Nonempty} ⊆
        (⋃ k ∈ {k | (Set.range (W.M_B k).disc.framing ∩ U₁).Nonempty}, {i | capBIdx i = k}) ∪
        (⋃ t ∈ {t | (Set.range (S0.topCap0 t).disc.framing ∩ U₂).Nonempty}, {i | topIdx i = t}) := by
      rintro i ⟨y, hyK, hyU1, hyU2⟩
      rcases hyK with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
      · left
        have hv_b := hKB_ball (capBIdx i) ⟨i, rfl⟩ hv
        let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv_b).le.trans (by norm_num))⟩
        refine Set.mem_biUnion ?_ rfl
        refine ⟨(W.M_B (capBIdx i)).disc.core vD, (W.M_B (capBIdx i)).disc.range_core_subset ⟨vD, rfl⟩, ?_⟩
        rwa [← discCoreMap4D_eq_core _ vD]
      · right
        have hu_b := hKA_ball (topIdx i) ⟨i, rfl⟩ hu
        let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu_b).le.trans (by norm_num))⟩
        refine Set.mem_biUnion ?_ rfl
        refine ⟨(S0.topCap0 (topIdx i)).disc.core uD, (S0.topCap0 (topIdx i)).disc.range_core_subset ⟨uD, rfl⟩, ?_⟩
        rwa [← discCoreMap4D_eq_core _ uD]
    exact ((hU1_fin.biUnion fun k _ => hIdx_fin_per_MB k).union
      (hU2_fin.biUnion fun t _ => hIdx_fin_per_top t)).subset hsub
  obtain ⟨V_vor, hVvor_open, hVvor_sub, hVvor_pw⟩ :=
    r2b_voronoi_open_sep K_strip hKstrip_cpt hKstrip_ne hKstrip_pw hKstrip_lf
  -- 7. Build closed `Obs_col i`, verify `K_strip i ∩ Obs_col i = ∅`, and define `U_col i`!
  let p₀ (i : Sub32PairIdx S0) : M := (W.M_B (capBIdx i)).disc.core (vPos i)
  let Obs_col (i : Sub32PairIdx S0) : Set M :=
    v0Stage4Obs Qv ∪
    s32cFullObstacle Qv hLift S1 S2_r1 ∪
    (⋃ k' : {k' : Qv.Q.S.κ // k' ≠ capBIdx i}, Set.range (W.M_B k'.1).disc.core) ∪
    (⋃ t' : {t' : Extra05TopCapIdx S2_r1 // t' ≠ topIdx i}, Set.range (S0.topCap0 t'.1).disc.core) ∪
    ((W.M_B (capBIdx i)).disc.core '' {v : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖}) ∪
    ((S0.topCap0 (topIdx i)).disc.core '' {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖})
  have hObs_col_cl : ∀ i, IsClosed (Obs_col i) := fun i => by
    have hv0_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
    have hfull_cl : IsClosed (s32cFullObstacle Qv hLift S1 S2_r1) := s32c_fullObstacle_isClosed Qv hLift S1 S2_r1
    have hMB_for_cl : IsClosed (⋃ k' : {k' : Qv.Q.S.κ // k' ≠ capBIdx i}, Set.range (W.M_B k'.1).disc.core) :=
      ((hMB_lf.subset fun k => (W.M_B k).disc.range_core_subset).comp_injective Subtype.val_injective).isClosed_iUnion
        fun k' => (isCompact_range (W.M_B k'.1).disc.core.continuous).isClosed
    have hTop_for_cl : IsClosed (⋃ t' : {t' : Extra05TopCapIdx S2_r1 // t' ≠ topIdx i}, Set.range (S0.topCap0 t'.1).disc.core) :=
      ((hTop_lf.subset fun t => (S0.topCap0 t).disc.range_core_subset).comp_injective Subtype.val_injective).isClosed_iUnion
        fun t' => (isCompact_range (S0.topCap0 t'.1).disc.core.continuous).isClosed
    have hMB_out_cl : IsClosed ((W.M_B (capBIdx i)).disc.core '' {v : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖}) :=
      ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (W.M_B (capBIdx i)).disc.core.continuous).isClosed
    have hTop_out_cl : IsClosed ((S0.topCap0 (topIdx i)).disc.core '' {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖}) :=
      ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (S0.topCap0 (topIdx i)).disc.core.continuous).isClosed
    exact ((((hv0_cl.union hfull_cl).union hMB_for_cl).union hTop_for_cl).union hMB_out_cl).union hTop_out_cl
  have hKstrip_disj_Obs : ∀ i, Disjoint (K_strip i) (Obs_col i) := fun i => by
    rw [Set.disjoint_left]
    rintro y (⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩) hObs
    · have hv_b : v ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKB_ball (capBIdx i) ⟨i, rfl⟩ hv
      have hv_lt : ‖v‖ < 1 / 2 := mem_ball_zero_iff.mp hv_b
      let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr (hv_lt.le.trans (by norm_num))⟩
      have hcore : discCoreMap4D (W.M_B (capBIdx i)).disc v = (W.M_B (capBIdx i)).disc.core vD :=
        discCoreMap4D_eq_core _ vD
      rw [hcore] at hObs
      rcases hObs with (((((hv0 | hfull) | hMBf) | hTopf) | ⟨v', hv'ge, hv'Eq⟩) | ⟨u', hu'ge, hu'Eq⟩)
      · exact sub32_01b3_MB_half_clear_v0Obs W (capBIdx i) vD hv_lt hv0
      · exact sub32_01b3_MB_half_clear_fullObs W (capBIdx i) vD hv_lt hfull
      · rcases Set.mem_iUnion.mp hMBf with ⟨⟨k', hne⟩, v', hv'Eq⟩
        exact Set.disjoint_left.mp (hKB_Z (capBIdx i) ⟨i, rfl⟩) hv
          ⟨vD, Or.inr (Set.mem_iUnion.mpr ⟨⟨k', hne⟩, (vD, v'), hv'Eq.symm, rfl⟩), rfl⟩
      · rcases Set.mem_iUnion.mp hTopf with ⟨⟨t', hne⟩, u', hu'Eq⟩
        by_cases hvP : v = (vPos i).1
        · have hvDE : vD = vPos i := Subtype.ext hvP
          rw [hvDE] at hu'Eq
          exact S0.hNo_triple_top_top_MB (capBIdx i) (topIdx i) t' hne.symm (uPos i) u' (vPos i)
            (hMeetPos i) hu'Eq
        · by_cases hvN : v = (vNeg i).1
          · have hvDE : vD = vNeg i := Subtype.ext hvN
            rw [hvDE] at hu'Eq
            exact S0.hNo_triple_top_top_MB (capBIdx i) (topIdx i) t' hne.symm (uNeg i) u' (vNeg i)
              (hMeetNeg i) hu'Eq
          · exact Set.disjoint_left.mp (hKB_disj_ZB i) hv
              (Or.inr ⟨hv_b, hvP, hvN, t', u', by rw [hcore]; exact hu'Eq.symm⟩)
      · have hne : vD ≠ v' := fun h => by
          have : ‖(v' : Euc 2)‖ < 1 / 2 := h ▸ hv_lt
          have hv'ge' : (1 / 2 : ℝ) ≤ ‖(v' : Euc 2)‖ := hv'ge
          linarith
        exact Set.disjoint_left.mp (hKB_Z (capBIdx i) ⟨i, rfl⟩) hv
          ⟨vD, Or.inl ⟨(vD, v'), ⟨hne, hv'Eq.symm⟩, rfl⟩, rfl⟩
      · have hu'lt : ‖(u' : Euc 2)‖ < 1 / 2 := (S0.hTop0_hit_inner (capBIdx i) (topIdx i) u' vD hu'Eq).1
        have hu'ge' : (1 / 2 : ℝ) ≤ ‖(u' : Euc 2)‖ := hu'ge
        linarith
    · have hu_b : u ∈ Metric.ball (0 : Euc 2) (1 / 2) := hKA_ball (topIdx i) ⟨i, rfl⟩ hu
      have hu_lt : ‖u‖ < 1 / 2 := mem_ball_zero_iff.mp hu_b
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hu_lt.le.trans (by norm_num))⟩
      have hcore : discCoreMap4D (S0.topCap0 (topIdx i)).disc u = (S0.topCap0 (topIdx i)).disc.core uD :=
        discCoreMap4D_eq_core _ uD
      rw [hcore] at hObs
      rcases hObs with (((((hv0 | (hS1 | hWh)) | hMBf) | hTopf) | ⟨v', hv'ge, hv'Eq⟩) | ⟨u', hu'ge, hu'Eq⟩)
      · exact S0.hTop0_half_clear_v0Obs (topIdx i) uD hu_lt hv0
      · exact sub32_01b3_topCap_half_clear_stage1Obs S0 (topIdx i) uD hu_lt hS1
      · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
        exact Set.disjoint_left.mp (hKA_Z (topIdx i) ⟨i, rfl⟩) hu
          ⟨uD, Or.inr (Set.mem_iUnion.mpr ⟨l, hu_lt, hl⟩), rfl⟩
      · rcases Set.mem_iUnion.mp hMBf with ⟨⟨k', hne⟩, v', hv'Eq⟩
        by_cases huP : u = (uPos i).1
        · have huDE : uD = uPos i := Subtype.ext huP
          rw [huDE] at hv'Eq
          exact S0.hNo_triple_top_MB_MB (capBIdx i) k' (topIdx i) hne.symm (uPos i) (vPos i) v'
            (hMeetPos i) hv'Eq.symm
        · by_cases huN : u = (uNeg i).1
          · have huDE : uD = uNeg i := Subtype.ext huN
            rw [huDE] at hv'Eq
            exact S0.hNo_triple_top_MB_MB (capBIdx i) k' (topIdx i) hne.symm (uNeg i) (vNeg i) v'
              (hMeetNeg i) hv'Eq.symm
          · exact Set.disjoint_left.mp (hKA_disj_ZA i) hu
              (Or.inr ⟨hu_b, huP, huN, k', v', by rw [hcore]; exact hv'Eq.symm⟩)
      · rcases Set.mem_iUnion.mp hTopf with ⟨⟨t', hne⟩, u', hu'Eq⟩
        exact Set.disjoint_left.mp (hKA_Z (topIdx i) ⟨i, rfl⟩) hu
          ⟨uD, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨t', hne⟩, (uD, u'), hu'Eq.symm, rfl⟩)), rfl⟩
      · have hv'lt : ‖(v' : Euc 2)‖ < 1 / 2 := (S0.hTop0_hit_inner (capBIdx i) (topIdx i) uD v' hv'Eq.symm).2
        have hv'ge' : (1 / 2 : ℝ) ≤ ‖(v' : Euc 2)‖ := hv'ge
        linarith
      · have hne : uD ≠ u' := fun h => by
          have : ‖(u' : Euc 2)‖ < 1 / 2 := h ▸ hu_lt
          have hu'ge' : (1 / 2 : ℝ) ≤ ‖(u' : Euc 2)‖ := hu'ge
          linarith
        exact Set.disjoint_left.mp (hKA_Z (topIdx i) ⟨i, rfl⟩) hu
          ⟨uD, Or.inl (Or.inl ⟨(uD, u'), ⟨hne, hu'Eq.symm⟩, rfl⟩), rfl⟩
  have hη_1lip : ∀ x y : HalfLine,
      |extra05_r2WhitRadius η_fill x - extra05_r2WhitRadius η_fill y| ≤ dist x y := fun x y =>
    (s32c_r2Whit_lipschitz η_fill x y).trans (by nlinarith [dist_nonneg (x := x) (y := y)])
  have hKstrip_shell : ∀ i, ∀ y ∈ K_strip i,
      dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i)) := fun i y hy => by
    have hr1_eq : extra05_r1CapRadius η_fill (r (p₀ i)) = extra05_r2WhitRadius η_fill (r (p₀ i)) / 12 := by
      change chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) (r (p₀ i)) = _
      rw [chainControlRadius_eq_div_of_one_lipschitz _ hη_1lip]; norm_num
    have hR0 : 0 < extra05_r2WhitRadius η_fill (r (p₀ i)) := (extra05_r2WhitRadius η_fill).pos (r (p₀ i))
    rcases hy with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
    · have hv_b := hKB_ball (capBIdx i) ⟨i, rfl⟩ hv
      let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv_b).le.trans (by norm_num))⟩
      rw [discCoreMap4D_eq_core _ vD]
      have h := W.validMB.hSmall (capBIdx i) (p₀ i) ((W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩)
        ((W.M_B (capBIdx i)).disc.core vD) ((W.M_B (capBIdx i)).disc.range_core_subset ⟨vD, rfl⟩)
      rw [hr1_eq] at h; linarith
    · have hu_b := hKA_ball (topIdx i) ⟨i, rfl⟩ hu
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu_b).le.trans (by norm_num))⟩
      rw [discCoreMap4D_eq_core _ uD]
      have h := S0.hTop0_small (topIdx i) (p₀ i)
        ((S0.topCap0 (topIdx i)).disc.range_core_subset ⟨uPos i, hMeetPos i⟩)
        ((S0.topCap0 (topIdx i)).disc.core uD) ((S0.topCap0 (topIdx i)).disc.range_core_subset ⟨uD, rfl⟩)
      rw [hr1_eq] at h; linarith
  let U_col (i : Sub32PairIdx S0) : Set M :=
    V_vor i ∩ (Obs_col i)ᶜ ∩
      {y : M | dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))}
  have hUcol_open : ∀ i, IsOpen (U_col i) := fun i =>
    ((hVvor_open i).inter (hObs_col_cl i).isOpen_compl).inter
      (s32c_isOpen_shell P.continuous_r (extra05_r2WhitRadius η_fill) (1 / 10 : ℝ) (p₀ i))
  have hKstrip_sub_Ucol : ∀ i, K_strip i ⊆ U_col i := fun i y hy =>
    ⟨⟨hVvor_sub i hy, Set.disjoint_left.mp (hKstrip_disj_Obs i) hy⟩, hKstrip_shell i y hy⟩
  -- 8. Call `r2b_tight_given_strips_whitney` for EVERY `i : Sub32PairIdx S0`!
  have hRaw_each : ∀ i : Sub32PairIdx S0,
      ∃ (φ_F φ_G : Euc 2 ≃ₜ Euc 2) (δ₀ ρ_c : ℝ) (Φ_col : Euc4 → M)
        (Wr : FramedWhitneyDiscOnCollar4D r
          (r2bScaleRadius (1 / 4) (by norm_num) (extra05_r2WhitRadius η_fill))
          (v0Stage4Obs Qv) ρ_c Φ_col),
        0 < δ₀ ∧ δ₀ < 1 / 4 ∧ 0 < ρ_c ∧ ρ_c < δ₀ / 2 ∧
        ContDiff ℝ ∞ φ_F ∧ ContDiff ℝ ∞ φ_F.symm ∧
        ContDiff ℝ ∞ φ_G ∧ ContDiff ℝ ∞ φ_G.symm ∧
        φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1 ∧
        φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
        (∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
          φ_F (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B_for i) ∧
        (∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
          φ_G (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A_for i) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
        Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
        (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
        Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_col i ∧
        (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
          Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
            discCoreMap4D (W.M_B (capBIdx i)).disc (φ_F (WithLp.toLp 2 ![s, t]))) ∧
        (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
          Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
            discCoreMap4D (S0.topCap0 (topIdx i)).disc (φ_G (WithLp.toLp 2 ![t, s]))) ∧
        (∀ y ∈ Wr.Ψ_W '' Metric.thickening Wr.r_W parabLens4D,
          dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))) := fun i => by
    obtain ⟨D_orig, hDorig_bdy, hDorig_disj, hDorig_small⟩ :=
      (S0.hTop0_pair (capBIdx i) (topIdx i)).fill i.2.2.1
    obtain ⟨D_seg, hDseg_bdy, hDseg_rng⟩ :=
      sub32_reflect_whitneySegLoop (hMeetPos i) (hMeetNeg i) D_orig hDorig_bdy
    have hSignP_swap : manifoldTransverseSign4D P.orient
        (discCoreMap4D (W.M_B (capBIdx i)).disc) (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
        (vPos i).1 (uPos i).1 = 1 := by
      rw [sub32_manifoldTransverseSign4D_swap P.orient (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
        (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMeetPos i)]
      exact hSignPos i
    have hSignN_swap : manifoldTransverseSign4D P.orient
        (discCoreMap4D (W.M_B (capBIdx i)).disc) (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
        (vNeg i).1 (uNeg i).1 = -1 := by
      rw [sub32_manifoldTransverseSign4D_swap P.orient (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
        (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMeetNeg i)]
      exact hSignNeg i
    have hB_inj : Set.InjOn (discCoreMap4D (W.M_B (capBIdx i)).disc) (Metric.ball (0 : Euc 2) (1 / 2) \ Z_B_for i) := by
      rintro v₁ ⟨hv1_b, hv1_Z⟩ v₂ ⟨hv2_b, _⟩ hEq
      by_contra hne
      let v1D : ClosedD2 := ⟨v₁, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv1_b).le.trans (by norm_num))⟩
      let v2D : ClosedD2 := ⟨v₂, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv2_b).le.trans (by norm_num))⟩
      have hEq' : (W.M_B (capBIdx i)).disc.core v1D = (W.M_B (capBIdx i)).disc.core v2D := by
        rw [← discCoreMap4D_eq_core _ v1D, ← discCoreMap4D_eq_core _ v2D]; exact hEq
      exact hv1_Z (Or.inl ⟨v1D, Or.inl ⟨(v1D, v2D), ⟨fun h => hne (congrArg Subtype.val h), hEq'⟩, rfl⟩, rfl⟩)
    have hA_inj : Set.InjOn (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (Metric.ball (0 : Euc 2) (1 / 2) \ Z_A_for i) := by
      rintro u₁ ⟨hu1_b, hu1_Z⟩ u₂ ⟨hu2_b, _⟩ hEq
      by_contra hne
      let u1D : ClosedD2 := ⟨u₁, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu1_b).le.trans (by norm_num))⟩
      let u2D : ClosedD2 := ⟨u₂, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu2_b).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 (topIdx i)).disc.core u1D = (S0.topCap0 (topIdx i)).disc.core u2D := by
        rw [← discCoreMap4D_eq_core _ u1D, ← discCoreMap4D_eq_core _ u2D]; exact hEq
      exact hu1_Z (Or.inl ⟨u1D, Or.inl (Or.inl ⟨(u1D, u2D), ⟨fun h => hne (congrArg Subtype.val h), hEq'⟩, rfl⟩), rfl⟩)
    have hBA_only : ∀ v ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B_for i,
        ∀ u ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A_for i,
        discCoreMap4D (W.M_B (capBIdx i)).disc v = discCoreMap4D (S0.topCap0 (topIdx i)).disc u →
        (v = (vPos i).1 ∧ u = (uPos i).1) ∨ (v = (vNeg i).1 ∧ u = (uNeg i).1) := by
      rintro v ⟨hv_b, hv_Z⟩ u ⟨hu_b, _⟩ hEq
      let vD : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv_b).le.trans (by norm_num))⟩
      let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hu_b).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 (topIdx i)).disc.core uD = (W.M_B (capBIdx i)).disc.core vD := by
        rw [← discCoreMap4D_eq_core _ uD, ← discCoreMap4D_eq_core _ vD]; exact hEq.symm
      by_cases hvP : v = (vPos i).1
      · left; refine ⟨hvP, ?_⟩
        have hvDE : vD = vPos i := Subtype.ext hvP
        rw [hvDE, ← hMeetPos i] at hEq'
        exact congrArg Subtype.val (S0.hNo_DP_top_on_MB (capBIdx i) (topIdx i) (uPos i) (vPos i) (hMeetPos i) uD hEq')
      · by_cases hvN : v = (vNeg i).1
        · right; refine ⟨hvN, ?_⟩
          have hvDE : vD = vNeg i := Subtype.ext hvN
          rw [hvDE, ← hMeetNeg i] at hEq'
          exact congrArg Subtype.val (S0.hNo_DP_top_on_MB (capBIdx i) (topIdx i) (uNeg i) (vNeg i) (hMeetNeg i) uD hEq')
        · exfalso
          exact hv_Z (Or.inr ⟨hv_b, hvP, hvN, topIdx i, uD, by rw [discCoreMap4D_eq_core _ vD]; exact hEq'.symm⟩)
    obtain ⟨φ_F, φ_G, δ₀, ρ_c, Φ_col, Wr, hδ0, hδ1, hρ0, hρ1, hφF_cd, hφF_inv, hφG_cd, hφG_inv,
        hφF_neg, hφF_pos, hφG_neg, hφG_pos, hφF_in, hφG_in, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_sub,
        hΦ_shF, hΦ_shG, hWr_sh, _, _, _⟩ :=
      r2b_tight_given_strips_whitney P.orient P.continuous_r hη_1lip (v0Stage4Obs_isClosed Qv hLift)
        (W.M_B (capBIdx i)) (S0.topCap0 (topIdx i))
        (W.validMB.hSmall (capBIdx i)) (S0.hTop0_small (topIdx i))
        (sub32_01b3_MB_half_clear_v0Obs W (capBIdx i)) (S0.hTop0_half_clear_v0Obs (topIdx i))
        (hInnerPos i).2 (hInnerNeg i).2 (hInnerPos i).1 (hInnerNeg i).1
        (hMeetPos i).symm (hMeetNeg i).symm hSignP_swap hSignN_swap
        hB_inj hA_inj hBA_only
        (ΦB_of i) (ΦA_of i) (hεB0 (capBIdx i)) (hεA0 (topIdx i))
        (hΦB_cd (capBIdx i) ⟨i, rfl⟩) (hΦB_inv (capBIdx i) ⟨i, rfl⟩)
        (hΦA_cd (topIdx i) ⟨i, rfl⟩) (hΦA_inv (topIdx i) ⟨i, rfl⟩)
        (hΦB0 (capBIdx i) ⟨i, rfl⟩) (hΦB1 (capBIdx i) ⟨i, rfl⟩)
        (hΦA0 (topIdx i) ⟨i, rfl⟩) (hΦA1 (topIdx i) ⟨i, rfl⟩)
        (fun w hw0 hw1 =>
          have hm := hStripB (capBIdx i) ⟨i, rfl⟩ w hw0 hw1
          ⟨hKB_ball (capBIdx i) ⟨i, rfl⟩ hm, Set.disjoint_left.mp (hKB_disj_ZB i) hm⟩)
        (fun w hw0 hw1 =>
          have hm := hStripA (topIdx i) ⟨i, rfl⟩ w hw0 hw1
          ⟨hKA_ball (topIdx i) ⟨i, rfl⟩ hm, Set.disjoint_left.mp (hKA_disj_ZA i) hm⟩)
        (hUcol_open i)
        (Set.disjoint_left.mpr fun _ hy hV => hy.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hV))))))
        (fun _ hy => hy.2)
        (fun s hs => hKstrip_sub_Ucol i (Or.inl ⟨ΦB_of i (WithLp.toLp 2 ![s, 0]),
          hStripB (capBIdx i) ⟨i, rfl⟩ (WithLp.toLp 2 ![s, 0]) hs (by simpa using (hεB0 (capBIdx i)).le), rfl⟩))
        (fun s hs => hKstrip_sub_Ucol i (Or.inr ⟨ΦA_of i (WithLp.toLp 2 ![s, 0]),
          hStripA (topIdx i) ⟨i, rfl⟩ (WithLp.toLp 2 ![s, 0]) hs (by simpa using (hεA0 (topIdx i)).le), rfl⟩))
        D_seg hDseg_bdy (by rw [hDseg_rng]; exact hDorig_disj) (by rw [hDseg_rng]; exact hDorig_small)
        (B_pr := 0) (surf := Fin.elim0) (fun j => j.elim0)
        (P_pts := ∅) Set.finite_empty
        (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
    exact ⟨φ_F, φ_G, δ₀, ρ_c, Φ_col, Wr, hδ0, hδ1, hρ0, hρ1, hφF_cd, hφF_inv, hφG_cd, hφG_inv,
      hφF_neg, hφF_pos, hφG_neg, hφG_pos, hφF_in, hφG_in, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_sub,
      hΦ_shF, hΦ_shG, hWr_sh⟩
  choose φ_F φ_G δ₀ ρ_c Φ_col W_raw hδ0 hδ1 hρ0 hρ_lt_halfδ hφF_cd hφF_inv hφG_cd hφG_inv
    hφF_neg hφF_pos hφG_neg hφG_pos hφF_in hφG_in hΦ_sm hΦ_inj hΦ_bij hΦ_sub
    hΦ_shF hΦ_shG hRaw_shell using hRaw_each
  let δ_strip (i : Sub32PairIdx S0) : ℝ := ρ_c i / 5
  have hδs0 : ∀ i, 0 < δ_strip i := fun i => by dsimp only [δ_strip]; linarith [hρ0 i]
  have hδs_lt : ∀ i, δ_strip i < ρ_c i / 4 := fun i => by dsimp only [δ_strip]; linarith [hρ0 i]
  have hδs_le_δ0 : ∀ i, δ_strip i ≤ δ₀ i := fun i => by dsimp only [δ_strip]; linarith [hρ_lt_halfδ i, hρ0 i]
  have hρc1 : ∀ i, ρ_c i < 1 / 4 := fun i => by linarith [hρ_lt_halfδ i, hδ1 i]
  -- 9. Anchor `(9/20)`-shell local finiteness & countability of `Sub32PairIdx S0`!
  let AnchShell (i : Sub32PairIdx S0) : Set M :=
    {y : M | dist (r (p₀ i)) (r y) ≤ (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))}
  have hAnchK_lf : LocallyFinite fun k : Qv.Q.S.κ =>
      ⋃ i : {i : Sub32PairIdx S0 // capBIdx i = k}, AnchShell i.1 := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hMB_lf ?_
    intro R
    obtain ⟨L, hL_nn, hL⟩ := exists_bound_controlRadius_on_Iic (extra05_r2WhitRadius η_fill) R
    refine ⟨R + L, fun k y hy hyr => ?_⟩
    rcases Set.mem_iUnion.mp hy with ⟨⟨i, hik⟩, hdist⟩
    have hd : dist (r (p₀ i)) (r y) ≤ (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i)) := hdist
    have hlip := s32c_r2Whit_lipschitz η_fill (r (p₀ i)) (r y)
    have hsub_le : extra05_r2WhitRadius η_fill (r (p₀ i)) - extra05_r2WhitRadius η_fill (r y) ≤
        (1 / 12 : ℝ) * dist (r (p₀ i)) (r y) := (abs_le.mp hlip).2
    have hηy_le : extra05_r2WhitRadius η_fill (r y) ≤ L := hL (r y) hyr
    have hd_le : dist (r (p₀ i)) (r y) ≤ L := by linarith
    have habs : |(r (p₀ i)).1 - (r y).1| ≤ L := by simpa [Subtype.dist_eq, Real.dist_eq] using hd_le
    refine ⟨p₀ i, ?_, by linarith [(abs_le.mp habs).2]⟩
    rw [← hik]; exact (W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩
  have hAnchor_lf : LocallyFinite AnchShell := fun x => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := hAnchK_lf x
    refine ⟨U, hU_nhds, ?_⟩
    refine (hU_fin.biUnion fun k _ => hIdx_fin_per_MB k).subset ?_
    rintro i ⟨y, hyA, hyU⟩
    exact Set.mem_biUnion ⟨y, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hyA⟩, hyU⟩ rfl
  have hIdx_countable : Countable (Sub32PairIdx S0) :=
    swarmW09B_countable_of_locallyFinite_nonempty hAnchor_lf fun i =>
      ⟨p₀ i, by
        change dist (r (p₀ i)) (r (p₀ i)) ≤ _
        rw [dist_self]
        exact mul_nonneg (by norm_num) ((extra05_r2WhitRadius η_fill).pos (r (p₀ i))).le⟩
  -- 10. Assemble `Sub32Stage0RawWhitney S0`!
  refine ⟨{
    capBIdx := capBIdx
    topIdx := topIdx
    uPos := uPos
    vPos := vPos
    uNeg := uNeg
    vNeg := vNeg
    hMeetPos := hMeetPos
    hMeetNeg := hMeetNeg
    hInnerPos := hInnerPos
    hInnerNeg := hInnerNeg
    hSignPos := hSignPos
    hSignNeg := hSignNeg
    hCoverHits := hCoverHits
    hPair_disj := hPair_disj
    ρ_c := ρ_c
    hρc0 := hρ0
    hρc1 := hρc1
    Φ_col := Φ_col
    hΦ_sm := hΦ_sm
    hΦ_inj := hΦ_inj
    hΦ_bij := hΦ_bij
    φ_F := φ_F
    φ_G := φ_G
    hφF_cd := hφF_cd
    hφF_inv := hφF_inv
    hφG_cd := hφG_cd
    hφG_inv := hφG_inv
    δ_strip := δ_strip
    hδs0 := hδs0
    hδs_lt := hδs_lt
    hφF_pts := fun i => ⟨hφF_pos i, hφF_neg i⟩
    hφG_pts := fun i => ⟨hφG_pos i, hφG_neg i⟩
    hφF_ball := fun i => by
      rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
      have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext a; fin_cases a <;> rfl
      rw [hq_eq]
      exact (hφF_in i (q 0) (q 1) (hq0.trans (by linarith [hδs_le_δ0 i])) (hq1.trans (hδs_le_δ0 i))).1
    hφG_ball := fun i => by
      rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
      have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext a; fin_cases a <;> rfl
      rw [hq_eq]
      exact (hφG_in i (q 0) (q 1) (hq1.trans (by linarith [hδs_le_δ0 i])) (hq0.trans (hδs_le_δ0 i))).1
    hΦ_sheetF := fun i s t hs ht =>
      hΦ_shF i s t (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))
    hΦ_sheetG := fun i t s hs ht =>
      hΦ_shG i t s (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))
    hF_strip_clean := fun i k v hv s t hs ht hEq => by
      rw [hΦ_shF i s t (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))] at hEq
      set w := φ_F i (WithLp.toLp 2 ![s, t])
      have hw := hφF_in i s t (hs.trans (by linarith [hδs_le_δ0 i])) (ht.trans (hδs_le_δ0 i))
      let vD : ClosedD2 := ⟨v, hv⟩
      let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hw.1).le.trans (by norm_num))⟩
      have hEq' : (W.M_B k).disc.core vD = (W.M_B (capBIdx i)).disc.core wD := by
        rw [← discCoreMap4D_eq_core _ vD, ← discCoreMap4D_eq_core _ wD]; exact hEq
      have hk : k = capBIdx i := by
        by_contra hne
        exact hw.2 (Or.inl ⟨wD, Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hne⟩, (wD, vD), hEq'.symm, rfl⟩), rfl⟩)
      refine ⟨hk, ?_⟩
      subst hk
      by_contra hvne
      exact hw.2 (Or.inl ⟨wD, Or.inl ⟨(wD, vD), ⟨fun h => hvne (congrArg Subtype.val h).symm, hEq'.symm⟩, rfl⟩, rfl⟩)
    hG_strip_clean := fun i t u hu t' s hs ht' hEq => by
      rw [hΦ_shG i t' s (hs.trans (by linarith [hδs_lt i])) (ht'.trans_lt (hδs_lt i))] at hEq
      set w := φ_G i (WithLp.toLp 2 ![t', s])
      have hw := hφG_in i t' s (hs.trans (by linarith [hδs_le_δ0 i])) (ht'.trans (hδs_le_δ0 i))
      let uD : ClosedD2 := ⟨u, hu⟩
      let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hw.1).le.trans (by norm_num))⟩
      have hEq' : (S0.topCap0 t).disc.core uD = (S0.topCap0 (topIdx i)).disc.core wD := by
        rw [← discCoreMap4D_eq_core _ uD, ← discCoreMap4D_eq_core _ wD]; exact hEq
      have htEq : t = topIdx i := by
        by_contra hne
        exact hw.2 (Or.inl ⟨wD, Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨t, hne⟩, (wD, uD), hEq'.symm, rfl⟩)), rfl⟩)
      refine ⟨htEq, ?_⟩
      subst htEq
      by_contra hune
      exact hw.2 (Or.inl ⟨wD, Or.inl (Or.inl ⟨(wD, uD), ⟨fun h => hune (congrArg Subtype.val h).symm, hEq'.symm⟩, rfl⟩), rfl⟩)
    hG_arc_off_B := fun i k v hv s hs hEq => by
      rw [hΦ_shG i 0 s (by linarith [hδs_lt i, hρ0 i]) (by simpa using hδs0 i |>.trans (hδs_lt i))] at hEq
      set w := φ_G i (WithLp.toLp 2 ![(0 : ℝ), s])
      have hw := hφG_in i 0 s (by linarith [hδ0 i]) (by simpa using (hδ0 i).le)
      have hwP : w ≠ (uPos i).1 := fun h => by
        rw [← hφG_pos i] at h
        have h1 := congrArg (fun z : Euc 2 => z 1) ((φ_G i).injective h)
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        linarith [(abs_lt.mp hs).2]
      have hwN : w ≠ (uNeg i).1 := fun h => by
        rw [← hφG_neg i] at h
        have h1 := congrArg (fun z : Euc 2 => z 1) ((φ_G i).injective h)
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        linarith [(abs_lt.mp hs).1]
      exact hw.2 (Or.inr ⟨hw.1, hwP, hwN, k, ⟨v, hv⟩, hEq.symm.trans (discCoreMap4D_eq_core _ ⟨v, hv⟩)⟩)
    hF_arc_off_T := fun i t u hu s hs hEq => by
      rw [hΦ_shF i s 0 (by linarith [hδs_lt i, hρ0 i]) (by simpa using hδs0 i |>.trans (hδs_lt i))] at hEq
      set w := φ_F i (WithLp.toLp 2 ![s, (0 : ℝ)])
      have hw := hφF_in i s 0 (by linarith [hδ0 i]) (by simpa using (hδ0 i).le)
      have hwP : w ≠ (vPos i).1 := fun h => by
        rw [← hφF_pos i] at h
        have h1 := congrArg (fun z : Euc 2 => z 0) ((φ_F i).injective h)
        simp only [Matrix.cons_val_zero] at h1
        linarith [(abs_lt.mp hs).2]
      have hwN : w ≠ (vNeg i).1 := fun h => by
        rw [← hφF_neg i] at h
        have h1 := congrArg (fun z : Euc 2 => z 0) ((φ_F i).injective h)
        simp only [Matrix.cons_val_zero] at h1
        linarith [(abs_lt.mp hs).1]
      exact hw.2 (Or.inr ⟨hw.1, hwP, hwN, t, ⟨u, hu⟩, hEq.symm.trans (discCoreMap4D_eq_core _ ⟨u, hu⟩)⟩)
    hCol_bdry_pw := fun i j hij =>
      (hVvor_pw hij).mono
        ((hΦ_sub i).trans fun _ hy => hy.1.1)
        ((hΦ_sub j).trans fun _ hy => hy.1.1)
    hCol_clear_v0Obs := fun i =>
      Set.disjoint_left.mpr fun _ hy hV =>
        ((hΦ_sub i hy).1.2) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hV)))))
    hCol_clear_fullObs := fun i =>
      Set.disjoint_left.mpr fun _ hy hF =>
        ((hΦ_sub i hy).1.2) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hF)))))
    hCol_clear_foreignMB := fun i k hne =>
      Set.disjoint_left.mpr fun _ hy hM =>
        ((hΦ_sub i hy).1.2) (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hne⟩, hM⟩)))))
    hCol_clear_foreignTop := fun i t hne =>
      Set.disjoint_left.mpr fun _ hy hT =>
        ((hΦ_sub i hy).1.2) (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨t, hne⟩, hT⟩))))
    hCol_shell := fun i y hy => (hΦ_sub i hy).2
    W_raw := W_raw
    hRaw_shell := hRaw_shell
    hIdx_countable := hIdx_countable
    hIdx_fin_per_MB := hIdx_fin_per_MB
    hIdx_fin_per_top := hIdx_fin_per_top
    hAnchor_lf := hAnchor_lf
  }⟩

end Stage0RawWhitney

#print axioms sub32_manifoldTransverseSign4D_swap
#print axioms sub32_reflect_whitneySegLoop
#print axioms sub32_stage0_build_raw_whitney

end Poincare4DModern.Core
