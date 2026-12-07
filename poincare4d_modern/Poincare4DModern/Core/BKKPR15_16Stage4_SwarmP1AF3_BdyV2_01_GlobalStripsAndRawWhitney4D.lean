import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting

/-!
# Frontier #3 `Sub3.2` — Module BdyV2_01: Global Simultaneous 2D Strips, Voronoi Collars & Tight Raw Whitney Discs
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_01_GlobalStripsAndRawWhitney4D`)

Bridges Stage 0 (Obstruction-11A-free clean `topCap0` + untouched `W.M_B`) directly to Step C
(`S32C_01..03`) and Step D (`03D1B` + `03D2B1`), closing the global Stage A+B gap of `Sub3.2`:

1. **Canonical Sign-Separated Pair Indexing (`BdyV2PairIdx`)**:
   Indexes every unordered `{p, inv p}` orbit of `S0.hTop0_pair k t` by its unique `+1`-signed
   representative `(uPos, vPos)`, with `(uNeg, vNeg) := inv (uPos, vPos)` (`-1`-signed), giving
   `hHitPos`, `hHitNeg`, `hOppSign`, `hCoverHits`, finite `capBIdx`/`topIdx` fibers, and pairwise
   distinct endpoints on every `W.M_B k` and every `S0.topCap0 t`.
2. **Simultaneous 2D Strip Routing + Voronoi Open Collar Separation**:
   - Routes all `m_k` strips on each `W.M_B k` and all `m_t` strips on each `S0.topCap0 t`
     simultaneously via `exists_disjoint_2d_strips_in_ball`, avoiding all self-double points and
     foreign cap-crossings.
   - Separates the locally finite family of pairwise-disjoint compact strip-arc envelopes via
     `r2b_voronoi_open_sep`, intersecting each open window with the open `(1/10)`-shell of
     `extra05_r2WhitRadius η_fill`, `(v0Stage4Obs Qv)ᶜ`, and `(s32cStage1Obstacle Qv hLift S1 S2_r1)ᶜ`.
3. **Parametric Tight Raw Framed Whitney Disc Family (`bdyV2_exists_global_strips_and_raw_whitney`)**:
   Calls `r2b_tight_given_strips_whitney` on every pair `i : Idx` (with vertical `ClosedD2`
   reflection adapting `topCap0 ↔ M_B` loop order and `bdyV2_sign_symm`), delivering:
   - exact `ρ_c`, `Φ_col`, `φ_F`, `φ_G`, `δ_strip`, `hΦ_sheetF`, `hΦ_sheetG`,
   - exact `hF_strip_clean`, `hG_strip_clean`, `hCol_bdry_pw`,
   - collars 100% disjoint from BOTH `v0Stage4Obs Qv` AND `s32cStage1Obstacle Qv hLift S1 S2_r1`,
   - raw tight `W_raw i : FramedWhitneyDiscOnCollar4D` inside the `(1/10) * η_r2W`-shell avoiding
     `v0Stage4Obs Qv` (including `b_A ∪ b_B`) and satisfying arbitrary per-pair smooth
     transversality / point-avoidance / curve-avoidance probes for Step C!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary 4D Sign Symmetry, Loop Reflection, and Fiber-Finite Local Finiteness -/

section Helpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Swapping the two 2D arguments of `manifoldTransverseSign4D` in dimension `2 + 2 = 4`
preserves sign (`(-1)^(2*2) = +1`). -/
lemma bdyV2_sign_symm (orient : SmoothOrientation4D M)
    (α β : Euc 2 → M) (a b : Euc 2) (hEq : α a = β b) :
    manifoldTransverseSign4D orient β α b a = manifoldTransverseSign4D orient α β a b := by
  dsimp only [manifoldTransverseSign4D, transverseSign]
  rw [← hEq]
  let S : Euc4 →ₗ[ℝ] Euc4 :=
    { toFun := fun z => WithLp.toLp 2 ![z 2, z 3, z 0, z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have hdetS : LinearMap.det S = 1 := by
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B]
    have hM : LinearMap.toMatrix B B S =
        !![(0 : ℝ), 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hBj : B j = EuclideanSpace.single j (1 : ℝ) := by
        ext k; simp [B, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
      rw [hBj]
      fin_cases i <;> fin_cases j <;> simp [B, S, EuclideanSpace.single]
    rw [hM]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  have hcomp :
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 (α a) ∘ β) (chartAt Euc4 (α a) ∘ α) b a).toLinearMap =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 (α a) ∘ α) (chartAt Euc4 (α a) ∘ β) a b).toLinearMap.comp S := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, transverseDiffMap,
      add_apply, ContinuousLinearMap.comp_apply]
    have hL : projLeft (show 2 + 2 = 4 by norm_num) (S z) =
        projRight (show 2 + 2 = 4 by norm_num) z := by
      ext i; fin_cases i <;> simp [projLeft, projRight, prodEucEquiv, S]
    have hR : projRight (show 2 + 2 = 4 by norm_num) (S z) =
        projLeft (show 2 + 2 = 4 by norm_num) z := by
      ext i; fin_cases i <;> simp [projLeft, projRight, prodEucEquiv, S]
    rw [hL, hR, add_comm]
  have hdet_eq :
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 (α a) ∘ β) (chartAt Euc4 (α a) ∘ α) b a).toLinearMap =
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 (α a) ∘ α) (chartAt Euc4 (α a) ∘ β) a b).toLinearMap := by
    rw [hcomp, LinearMap.det_comp, hdetS, mul_one]
  congr 1
  simp only [hdet_eq]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Reflecting `ClosedD2` across the horizontal axis `(x₀, x₁) ↦ (x₀, -x₁)` swaps the two halves
of `whitneySegLoop` while preserving `Set.range` verbatim. -/
lemma bdyV2_whitneySegLoop_swap
    {f g : C(ClosedD2, M)} {x₁ x₂ y₁ y₂ : ClosedD2}
    {h₁ : f x₁ = g y₁} {h₂ : f x₂ = g y₂}
    (D : C(ClosedD2, M))
    (hD_bdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
      whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂ z) :
    ∃ D' : C(ClosedD2, M),
      Set.range D' = Set.range D ∧
      ∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
        whitneySegLoop g f y₁ y₂ x₁ x₂ h₁.symm h₂.symm z := by
  let reflE : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![v 0, -v 1]
  have hrefl_cont : Continuous reflE :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg)
  have hrefl_norm (v : Euc 2) : ‖reflE v‖ = ‖v‖ := by
    have hsq : ‖reflE v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [reflE]
    nlinarith [norm_nonneg (reflE v), norm_nonneg v]
  have hrefl_inv (v : Euc 2) : reflE (reflE v) = v := by
    ext i; fin_cases i <;> simp [reflE]
  let reflD : C(ClosedD2, ClosedD2) :=
    ⟨fun u => ⟨reflE u.1, mem_closedBall_zero_iff.mpr (by rw [hrefl_norm]; exact mem_closedBall_zero_iff.mp u.2)⟩,
      (hrefl_cont.comp continuous_subtype_val).subtype_mk _⟩
  let D' : C(ClosedD2, M) := D.comp reflD
  refine ⟨D', ?_, fun z => ?_⟩
  · ext y; constructor
    · rintro ⟨u, rfl⟩; exact ⟨reflD u, rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨reflD u, ?_⟩
      change D (reflD (reflD u)) = D u
      congr 1; apply Subtype.ext; exact hrefl_inv u.1
  · let z' : BoundaryS1 := ⟨reflE z.1, mem_sphere_zero_iff_norm.mpr (by
      rw [hrefl_norm]; exact mem_sphere_zero_iff_norm.mp z.2)⟩
    have hz'_eq : reflD (boundaryS1ToD2 z) = boundaryS1ToD2 z' := Subtype.ext rfl
    change D (reflD (boundaryS1ToD2 z)) = _
    rw [hz'_eq, hD_bdy z']
    have hz0 : (z' : Euc 2) 0 = (z : Euc 2) 0 := rfl
    have hz1 : (z' : Euc 2) 1 = -(z : Euc 2) 1 := rfl
    dsimp only [whitneySegLoop, ContinuousMap.coe_mk]
    rw [hz1]
    have hsegF_eq : ∀ h0 h1 h0' h1',
        closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) h0 h1 =
        closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) h0' h1' := fun _ _ _ _ => by
      apply Subtype.ext; simp [closedD2Seg, hz0]
    have hsegG_eq : ∀ h0 h1 h0' h1',
        closedD2Seg y₁ y₂ ((1 - (z' : Euc 2) 0) / 2) h0 h1 =
        closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) h0' h1' := fun _ _ _ _ => by
      apply Subtype.ext; simp [closedD2Seg, hz0]
    by_cases hpos : (0 : ℝ) < (z : Euc 2) 1
    · rw [ite_eq_right (by linarith), ite_eq_left hpos.le, hsegG_eq]
    · by_cases hneg : (z : Euc 2) 1 < 0
      · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), hsegF_eq]
      · have hz10 : (z : Euc 2) 1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
        rw [hz10, neg_zero, ite_eq_left le_rfl, ite_eq_left le_rfl]
        have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
          rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
          simpa [Real.norm_eq_abs, sq_abs] using h.symm
        have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz10]
        rcases sq_eq_one_iff.mp h0sq with h1v | h1v
        · have hx : ∀ h0 h1, closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) h0 h1 = x₁ := fun _ _ =>
            Subtype.ext (by simp [closedD2Seg, hz0, h1v])
          have hy : ∀ h0 h1, closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) h0 h1 = y₁ := fun _ _ =>
            Subtype.ext (by simp [closedD2Seg, h1v])
          rw [hx, hy, h₁]
        · have hx : ∀ h0 h1, closedD2Seg x₁ x₂ ((1 - (z' : Euc 2) 0) / 2) h0 h1 = x₂ := fun _ _ =>
            Subtype.ext (by simp [closedD2Seg, hz0, h1v])
          have hy : ∀ h0 h1, closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) h0 h1 = y₂ := fun _ _ =>
            Subtype.ext (by simp [closedD2Seg, h1v])
          rw [hx, hy, h₂]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Pulling back a locally finite family along a map with finite fibers preserves `LocallyFinite`. -/
lemma bdyV2_locallyFinite_of_fiber_finite {X α β : Type*} [TopologicalSpace X]
    {f : α → Set X} (hf : LocallyFinite f) (π : β → α) (hfib : ∀ a, {b : β | π b = a}.Finite)
    {g : β → Set X} (hg : ∀ b, g b ⊆ f (π b)) :
    LocallyFinite g := by
  intro x
  obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
  refine ⟨U, hU_nhds, (hU_fin.biUnion fun a _ => hfib a).subset ?_⟩
  rintro b ⟨y, hyg, hyU⟩
  exact Set.mem_biUnion ⟨y, hg b hyg, hyU⟩ rfl

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- A compact set meets only finitely many members of any locally finite family. -/
lemma bdyV2_lf_finite_inter_compact {α : Type*} {f : α → Set M}
    (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {a : α | (C ∩ f a).Nonempty}.Finite :=
  (hf.finite_nonempty_inter_compact hC).subset fun _ ⟨y, hyC, hya⟩ => ⟨y, hya, hyC⟩

end Helpers

/-! ## Section 2: Stage-0 Clean-Cap Input Bundle & Stage A+B Output Bundle -/

section Structures

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Stage-0 clean top-cap bundle (generic free-radius version, field-for-field isomorphic to
`Sub32V2_01B2.Sub32Stage0CleanCaps`, keeping `M_B0 := W.M_B` untouched!). -/
structure BdyV2Stage0CleanCapsGen
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1) : Type where
  topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)
  hSub_framing : ∀ t, Set.range (topCap0 t).disc.framing ⊆ Set.range (extra05_topCap S2_r1 t).disc.framing
  hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite
  hTop0_finCross : ∀ t₁ t₂, t₁ ≠ t₂ →
    {p : ClosedD2 × ClosedD2 | (topCap0 t₁).disc.core p.1 = (topCap0 t₂).disc.core p.2}.Finite
  hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)
  hTop0_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing
  hTop0_ownBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩))
      ((S1.T k).stage.toThickened.thickening ∪
        if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)
  hTop0_otherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (Set.range (topCap0 ⟨k, j, b1, b2, i⟩).disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier))
  hTop0_foreignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier))
  hTop0_ownCollar : ∀ t : Extra05TopCapIdx S2_r1,
    Disjoint (Set.range (topCap0 t).disc.core)
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf)
  hTop0_foreignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hTop0_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (topCap0 t).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTop0_half_clear_v0Obs : ∀ t (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
    (topCap0 t).disc.core u ∉ v0Stage4Obs Qv
  hTop0_hit_inner : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hTop0_hit_transv : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1
  hTop0_pair : ∀ k t,
    SwarmV5.SwarmFilledPairing r η_r1 (v0Stage4Obs Qv)
      (topCap0 t).disc.core (W.M_B k).disc.core
      {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1 p.2.1)
  hNo_DP_top_on_MB : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∀ u' : ClosedD2, (topCap0 t).disc.core u' = (topCap0 t).disc.core u → u' = u
  hNo_DP_MB_on_top : ∀ k t (u v : ClosedD2),
    (topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∀ v' : ClosedD2, (W.M_B k).disc.core v' = (W.M_B k).disc.core v → v' = v
  hNo_triple_top_MB_MB : ∀ k₁ k₂ t, k₁ ≠ k₂ → ∀ u v₁ v₂ : ClosedD2,
    (topCap0 t).disc.core u = (W.M_B k₁).disc.core v₁ →
      (topCap0 t).disc.core u ≠ (W.M_B k₂).disc.core v₂
  hNo_triple_top_top_MB : ∀ k t₁ t₂, t₁ ≠ t₂ → ∀ u₁ u₂ v : ClosedD2,
    (topCap0 t₁).disc.core u₁ = (W.M_B k).disc.core v →
      (topCap0 t₂).disc.core u₂ ≠ (W.M_B k).disc.core v

/-- Canonical-radius abbreviation for `BdyV2Stage0CleanCapsGen`. -/
abbrev BdyV2Stage0CleanCaps
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) : Type :=
  BdyV2Stage0CleanCapsGen (extra05_r1CapRadius η_fill)
    (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
    Qv hLift S1 S2_r1 W

/-- Canonical sign-separated index type of all `(M_B k, topCap0 t)` intersection pairs:
each unordered `{p, inv p}` orbit is uniquely indexed by its `+1`-signed hit `(uPos, vPos)`. -/
def BdyV2PairIdxGen
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    {W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1}
    (S0 : BdyV2Stage0CleanCapsGen η_r1 η_body Qv hLift S1 S2_r1 W) : Type :=
  Σ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1),
    {p : {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} //
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc)
        p.1.1.1 p.1.2.1 = 1}

abbrev BdyV2PairIdx
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    {W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1}
    (S0 : BdyV2Stage0CleanCaps η_fill Qv hLift S1 S2_r1 W) : Type :=
  BdyV2PairIdxGen S0

/-- Parametric smooth general-position probe package supplied per pair `i : BdyV2PairIdxGen S0`
(e.g., intersecting Stage-1 retained bases, Stage-1 punctured tori, Stage-2 branch bodies, and
1D seam/attaching curves for Step C!). -/
structure BdyV2PairProbe (M : Type) [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] where
  B_pr : ℕ
  surf : Fin B_pr → Euc 2 → M
  hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j)
  P_pts : Set M
  hP_fin : P_pts.Finite
  C_pr : ℕ
  K_c : Fin C_pr → Set (Euc 1)
  curve : Fin C_pr → Euc 1 → M
  hKc_cpt : ∀ c, IsCompact (K_c c)
  hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)

/-- Complete Stage A+B output bundle (generic free-radius version): canonical pair data, globally
pairwise-disjoint smooth strips & Voronoi collars (disjoint from `v0Stage4Obs` AND
`s32cStage1Obstacle`), and tight raw framed Whitney discs in the `(1/10) * η_r2W` shell! -/
structure BdyV2RawWhitneyFamilyGen
    {η η_branch η_r1 η_body : ControlRadius} (η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S0 : BdyV2Stage0CleanCapsGen η_r1 η_body Qv hLift S1 S2_r1 W)
    (probe : BdyV2PairIdxGen S0 → BdyV2PairProbe M) : Type where
  topIdx : BdyV2PairIdxGen S0 → Extra05TopCapIdx S2_r1
  capBIdx : BdyV2PairIdxGen S0 → Qv.Q.S.κ
  uPos : BdyV2PairIdxGen S0 → ClosedD2
  uNeg : BdyV2PairIdxGen S0 → ClosedD2
  vPos : BdyV2PairIdxGen S0 → ClosedD2
  vNeg : BdyV2PairIdxGen S0 → ClosedD2
  hHitPos : ∀ i, (S0.topCap0 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i, (S0.topCap0 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i)
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (S0.topCap0 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (S0.topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∃ i : BdyV2PairIdxGen S0, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  hCapB_fib_fin : ∀ k : Qv.Q.S.κ, {i : BdyV2PairIdxGen S0 | capBIdx i = k}.Finite
  hTop_fib_fin : ∀ t : Extra05TopCapIdx S2_r1, {i : BdyV2PairIdxGen S0 | topIdx i = t}.Finite
  ρ_c : BdyV2PairIdxGen S0 → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc1 : ∀ i, ρ_c i < 1 / 4
  Φ_col : BdyV2PairIdxGen S0 → Euc4 → M
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  φ_F : BdyV2PairIdxGen S0 → (Euc 2 ≃ₜ Euc 2)
  φ_G : BdyV2PairIdxGen S0 → (Euc 2 ≃ₜ Euc 2)
  hφF_cd : ∀ i, ContDiff ℝ ∞ (φ_F i)
  hφF_inv : ∀ i, ContDiff ℝ ∞ (φ_F i).symm
  hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)
  hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm
  δ_strip : BdyV2PairIdxGen S0 → ℝ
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
  hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (W.M_B k).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (S0.topCap0 (topIdx i)).disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
      u.1 = φ_G i (WithLp.toLp 2 ![t, s])
  hCol_bdry_pw : Pairwise fun i j : BdyV2PairIdxGen S0 =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D)
  hCol_disj_v0Obs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (v0Stage4Obs Qv)
  hCol_disj_stage1Obs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (s32cStage1Obstacle Qv hLift S1 S2_r1)
  hCol_shell : ∀ i, ∀ y ∈ Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D,
    dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
      (1 / 10 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))
  W_raw : ∀ i : BdyV2PairIdxGen S0,
    FramedWhitneyDiscOnCollar4D r
      (r2bScaleRadius (1 / 4) (by norm_num) η_r2W)
      (v0Stage4Obs Qv) (ρ_c i) (Φ_col i)
  hWraw_shell : ∀ i, ∀ y ∈ (W_raw i).Ψ_W '' Metric.thickening (W_raw i).r_W parabLens4D,
    dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
      (1 / 10 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))
  hWraw_surf : ∀ i (j : Fin (probe i).B_pr),
    ∀ p ∈ lensInnerMap (W_raw i).ε '' Metric.closedBall (0 : Euc 2) (1 - (W_raw i).ε ^ 2 / 4),
    ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      IsManifoldTransverseAt 4 (W_raw i).wCore ((probe i).surf j) p u
  hWraw_pts : ∀ i,
    ∀ p ∈ lensInnerMap (W_raw i).ε '' Metric.closedBall (0 : Euc 2) (1 - (W_raw i).ε ^ 2 / 4),
      (W_raw i).wCore p ∉ (probe i).P_pts
  hWraw_curve : ∀ i (c : Fin (probe i).C_pr),
    ∀ p ∈ lensInnerMap (W_raw i).ε '' Metric.closedBall (0 : Euc 2) (1 - (W_raw i).ε ^ 2 / 4),
    ∀ s ∈ (probe i).K_c c,
      (W_raw i).wCore p ≠ (probe i).curve c s

/-- Canonical-radius abbreviation for `BdyV2RawWhitneyFamilyGen`. -/
abbrev BdyV2RawWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S0 : BdyV2Stage0CleanCaps η_fill Qv hLift S1 S2_r1 W)
    (probe : BdyV2PairIdx S0 → BdyV2PairProbe M) : Type :=
  BdyV2RawWhitneyFamilyGen (extra05_r2WhitRadius η_fill) Qv hLift S1 S2_r1 W S0 probe

end Structures

/-! ## Section 3: Stage A+B Construction Theorem -/

section StageABConstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every inner point `‖u‖ < 1/2` of `W.M_B k` avoids BOTH `v0Stage4Obs Qv` AND `s32cStage1Obstacle`. -/
lemma bdyV2_MB_half_clear_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (k : Qv.Q.S.κ) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
    (W.M_B k).disc.core u ∉ v0Stage4Obs Qv ∧
    (W.M_B k).disc.core u ∉ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  have hv0 : (W.M_B k).disc.core u ∉ v0Stage4Obs Qv := by
    rintro (((hW | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp (W.M_B k).disc.disjoint_K
        ((W.M_B k).disc.range_core_subset ⟨u, rfl⟩) hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (W.validMB.hOuterCollarCore k m)
        ⟨u, rfl⟩ (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
      exact Set.disjoint_left.mp (W.hMB_inner_clear_capBdy k m) ⟨u, hu, rfl⟩ hm
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (W.validMB.hInner_clear_neckSlab k m) ⟨u, hu, rfl⟩ hm
  refine ⟨hv0, ?_⟩
  rintro ((hObs | hS1) | hS2)
  · exact hv0 (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv hObs)
  · rcases Set.mem_iUnion.mp hS1 with ⟨l, hl⟩
    rw [S1.stage1_thickening_eq l] at hl
    rcases hl with hRet | hTor
    · exact Set.disjoint_left.mp (W.hRetBase_clear_MB k l) hRet ⟨u, rfl⟩
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hTor_clear_exact k l j) hj
        (Or.inr ⟨u, rfl⟩)
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hA | hB⟩
    · rcases Set.mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j).1 hj (Or.inr ⟨u, rfl⟩)
    · rcases Set.mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j).2 hj (Or.inr ⟨u, rfl⟩)

/-- Every inner point `‖u‖ < 1/2` of `S0.topCap0 t` avoids BOTH `v0Stage4Obs Qv` AND `s32cStage1Obstacle`. -/
lemma bdyV2_topCap0_half_clear_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S0 : BdyV2Stage0CleanCaps η_fill Qv hLift S1 S2_r1 W)
    (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
    (S0.topCap0 t).disc.core u ∉ v0Stage4Obs Qv ∧
    (S0.topCap0 t).disc.core u ∉ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  have hv0 : (S0.topCap0 t).disc.core u ∉ v0Stage4Obs Qv := S0.hTop0_half_clear_v0Obs t u hu
  refine ⟨hv0, ?_⟩
  have hopen : (S0.topCap0 t).disc.core u ∈ swarmTwoRoundOpenCap (S0.topCap0 t) :=
    ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
      mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩
  rintro ((hObs | hS1) | hS2)
  · exact hv0 (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv hObs)
  · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
    by_cases hmt : m = t.1
    · subst hmt
      rcases t with ⟨l, j, b1, b2, i⟩
      exact Set.disjoint_left.mp (S0.hTop0_ownBranch l j b1 b2 i) hopen (Or.inl hm)
    · exact Set.disjoint_left.mp (S0.hTop0_foreignBody t m hmt) ⟨u, rfl⟩ (Or.inl (Or.inl hm))
  · rcases Set.mem_iUnion.mp hS2 with ⟨m, hAB⟩
    by_cases hmt : m = t.1
    · subst hmt
      rcases t with ⟨l, j, b1, b2, i⟩
      have hOwn := S0.hTop0_ownBranch l j b1 b2 i
      have hOther := S0.hTop0_otherOwn l j b1 b2 i
      cases b1
      · dsimp only at hOwn hOther
        rcases hAB with hA | hB
        · rcases Set.mem_iUnion.mp hA with ⟨j', hj'⟩
          by_cases hjj : j' = j
          · rw [hjj] at hj'
            exact Set.disjoint_left.mp hOwn hopen (Or.inr hj')
          · exact Set.disjoint_left.mp hOther ⟨u, rfl⟩
              (Or.inl (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
        · exact Set.disjoint_left.mp hOther ⟨u, rfl⟩ (Or.inr hB)
      · dsimp only at hOwn hOther
        rcases hAB with hA | hB
        · exact Set.disjoint_left.mp hOther ⟨u, rfl⟩ (Or.inl hA)
        · rcases Set.mem_iUnion.mp hB with ⟨j', hj'⟩
          by_cases hjj : j' = j
          · rw [hjj] at hj'
            exact Set.disjoint_left.mp hOwn hopen (Or.inr hj')
          · exact Set.disjoint_left.mp hOther ⟨u, rfl⟩
              (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj⟩, hj'⟩))
    · rcases hAB with hA | hB
      · exact Set.disjoint_left.mp (S0.hTop0_foreignBody t m hmt) ⟨u, rfl⟩ (Or.inl (Or.inr hA))
      · exact Set.disjoint_left.mp (S0.hTop0_foreignBody t m hmt) ⟨u, rfl⟩ (Or.inr hB)

set_option maxHeartbeats 1600000 in
/-- **Main Stage A+B Theorem (`bdyV2_exists_global_strips_and_raw_whitney`)**:
Given Stage-0 clean caps `S0` and any per-pair smooth probe family `probe`, constructs the global
simultaneously-routed, Voronoi-separated raw tight framed Whitney disc family
`BdyV2RawWhitneyFamily` inside the `(1/10) * extra05_r2WhitRadius` shell with collars 100%
disjoint from BOTH `v0Stage4Obs Qv` AND `s32cStage1Obstacle Qv hLift S1 S2_r1`! -/
theorem bdyV2_exists_global_strips_and_raw_whitney
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (S0 : BdyV2Stage0CleanCaps η_fill Qv hLift S1 S2_r1 W)
    (probe : BdyV2PairIdx S0 → BdyV2PairProbe M) :
    Nonempty (BdyV2RawWhitneyFamily η_fill Qv hLift S1 S2_r1 W S0 probe) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (W.M_B k).disc.framing) := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    let p₀ : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic (extra05_r1CapRadius η_fill) R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
    have hy_MB : y ∈ Set.range (W.M_B k).disc.framing := ⟨p₀.1, (W.M_B k).disc.agrees_boundary p₀⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (W.validMB.hSmall k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  have hTop_lf : LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (S0.topCap0 t).disc.framing) :=
    S0.hTop0_lf
  -- ============================================================================
  -- STEP 1: Canonical pair projections, endpoints, covering, and fiber finiteness
  -- ============================================================================
  let Idx := BdyV2PairIdx S0
  let capBIdx : Idx → Qv.Q.S.κ := fun i => i.1
  let topIdx : Idx → Extra05TopCapIdx S2_r1 := fun i => i.2.1
  let uPos : Idx → ClosedD2 := fun i => i.2.2.1.1.1
  let vPos : Idx → ClosedD2 := fun i => i.2.2.1.1.2
  let negHit : ∀ i : Idx,
      {q : ClosedD2 × ClosedD2 | (S0.topCap0 (topIdx i)).disc.core q.1 = (W.M_B (capBIdx i)).disc.core q.2} :=
    fun i => (S0.hTop0_pair (capBIdx i) (topIdx i)).inv i.2.2.1
  let uNeg : Idx → ClosedD2 := fun i => (negHit i).1.1
  let vNeg : Idx → ClosedD2 := fun i => (negHit i).1.2
  have hHitPos : ∀ i : Idx,
      (S0.topCap0 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i) :=
    fun i => i.2.2.1.2
  have hHitNeg : ∀ i : Idx,
      (S0.topCap0 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i) :=
    fun i => (negHit i).2
  have hSignPos : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (uPos i).1 (vPos i).1 = 1 :=
    fun i => i.2.2.2
  have hSignNeg : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (uNeg i).1 (vNeg i).1 = -1 := fun i => by
    have hopp := (S0.hTop0_pair (capBIdx i) (topIdx i)).opposite i.2.2.1
    change manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (uNeg i).1 (vNeg i).1 =
      - manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (uPos i).1 (vPos i).1 at hopp
    rw [hSignPos i] at hopp; exact hopp
  have hOppSign : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (uPos i).1 (vPos i).1 =
      - manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc)
        (uNeg i).1 (vNeg i).1 := fun i => by
    rw [hSignPos i, hSignNeg i]; norm_num
  have hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
      (S0.topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i)) := by
    intro k t u v hEq
    let pair := S0.hTop0_pair k t
    let p : {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} :=
      ⟨(u, v), hEq⟩
    have habs : |manifoldTransverseSign4D P.orient
        (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1| = 1 :=
      pair.sign_abs p
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h1 | hm1
    · exact ⟨⟨k, t, ⟨p, h1⟩⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · have hinv1 : manifoldTransverseSign4D P.orient
          (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc)
          (pair.inv p).1.1.1 (pair.inv p).1.2.1 = 1 := by
        have ho := pair.opposite p
        change _ = - manifoldTransverseSign4D P.orient
          (discCoreMap4D (S0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) u.1 v.1 at ho
        rw [hm1] at ho; norm_num at ho; exact ho
      refine ⟨⟨k, t, ⟨pair.inv p, hinv1⟩⟩, rfl, rfl, Or.inr ?_⟩
      have hinv2 : pair.inv (pair.inv p) = p := pair.involutive p
      exact ⟨congrArg (fun x => x.1.1) hinv2.symm, congrArg (fun x => x.1.2) hinv2.symm⟩
  -- Uniqueness of pair index from either endpoint on `M_B` or on `topCap0`:
  have hPair_eq_of_vPos_eq : ∀ {i j : Idx}, capBIdx i = capBIdx j →
      (vPos i).1 = (vPos j).1 → i = j := by
    intro i j hk hv
    have hv' : vPos i = vPos j := Subtype.ext hv
    have ht : topIdx i = topIdx j := by
      by_contra hne
      have h1 := hHitPos i
      have h2 := hHitPos j
      rw [← hk, ← hv'] at h2
      exact S0.hNo_triple_top_top_MB (capBIdx i) (topIdx i) (topIdx j) hne
        (uPos i) (uPos j) (vPos i) h1 h2
    rcases i with ⟨ki, ti, ⟨⟨⟨ui, vi⟩, hi⟩, hsi⟩⟩
    rcases j with ⟨kj, tj, ⟨⟨⟨uj, vj⟩, hj⟩, hsj⟩⟩
    dsimp only [capBIdx, topIdx, uPos, vPos] at hk ht hv'
    subst hk; subst ht; subst hv'
    have hu : ui = uj := (S0.hNo_DP_top_on_MB ki ti ui vi hi uj (hj.trans hi.symm)).symm
    subst hu; rfl
  have hPair_eq_of_vNeg_eq : ∀ {i j : Idx}, capBIdx i = capBIdx j →
      (vNeg i).1 = (vNeg j).1 → i = j := by
    intro i j hk hv
    have hv' : vNeg i = vNeg j := Subtype.ext hv
    have ht : topIdx i = topIdx j := by
      by_contra hne
      have h1 := hHitNeg i
      have h2 := hHitNeg j
      rw [← hk, ← hv'] at h2
      exact S0.hNo_triple_top_top_MB (capBIdx i) (topIdx i) (topIdx j) hne
        (uNeg i) (uNeg j) (vNeg i) h1 h2
    rcases i with ⟨ki, ti, ⟨pi, hsi⟩⟩
    rcases j with ⟨kj, tj, ⟨pj, hsj⟩⟩
    dsimp only [capBIdx, topIdx, uNeg, vNeg, negHit] at hk ht hv'
    subst hk; subst ht
    have hu : ((S0.hTop0_pair ki ti).inv pi).1.1 = ((S0.hTop0_pair ki ti).inv pj).1.1 :=
      (S0.hNo_DP_top_on_MB ki ti _ _ ((S0.hTop0_pair ki ti).inv pi).2 _
        ((((S0.hTop0_pair ki ti).inv pj).2).trans (by rw [← hv']; exact ((S0.hTop0_pair ki ti).inv pi).2.symm))).symm
    have hinv_eq : (S0.hTop0_pair ki ti).inv pi = (S0.hTop0_pair ki ti).inv pj :=
      Subtype.ext (Prod.ext hu hv')
    have hp_eq : pi = pj := by
      rw [← (S0.hTop0_pair ki ti).involutive pi, ← (S0.hTop0_pair ki ti).involutive pj, hinv_eq]
    subst hp_eq; rfl
  have hVPos_ne_vNeg : ∀ {i j : Idx}, capBIdx i = capBIdx j → (vPos i).1 ≠ (vNeg j).1 := by
    intro i j hk hv
    have hv' : vPos i = vNeg j := Subtype.ext hv
    have ht : topIdx i = topIdx j := by
      by_contra hne
      have h1 := hHitPos i
      have h2 := hHitNeg j
      rw [← hk, ← hv'] at h2
      exact S0.hNo_triple_top_top_MB (capBIdx i) (topIdx i) (topIdx j) hne
        (uPos i) (uNeg j) (vPos i) h1 h2
    have h1 := hHitPos i
    have h2 := hHitNeg j
    rw [← hk, ← ht, ← hv'] at h2
    have hu : uPos i = uNeg j := (S0.hNo_DP_top_on_MB (capBIdx i) (topIdx i) (uPos i) (vPos i) h1
      (uNeg j) (h2.trans h1.symm)).symm
    have hsp := hSignPos i
    have hsn := hSignNeg j
    rw [← hk, ← ht, ← hu, ← hv'] at hsn
    omega
  have hPair_eq_of_uPos_eq : ∀ {i j : Idx}, topIdx i = topIdx j →
      (uPos i).1 = (uPos j).1 → i = j := by
    intro i j ht hu
    have hu' : uPos i = uPos j := Subtype.ext hu
    have hk : capBIdx i = capBIdx j := by
      by_contra hne
      have h1 := hHitPos i
      have h2 := hHitPos j
      rw [← ht, ← hu'] at h2
      exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne
        (uPos i) (vPos i) (vPos j) h1 h2
    have h1 := hHitPos i
    have h2 := hHitPos j
    rw [← ht, ← hk, ← hu'] at h2
    have hv : vPos i = vPos j := (S0.hNo_DP_MB_on_top (capBIdx i) (topIdx i) (uPos i) (vPos i) h1
      (vPos j) (h2.symm.trans h1)).symm
    exact hPair_eq_of_vPos_eq hk (congrArg Subtype.val hv)
  have hPair_eq_of_uNeg_eq : ∀ {i j : Idx}, topIdx i = topIdx j →
      (uNeg i).1 = (uNeg j).1 → i = j := by
    intro i j ht hu
    have hu' : uNeg i = uNeg j := Subtype.ext hu
    have hk : capBIdx i = capBIdx j := by
      by_contra hne
      have h1 := hHitNeg i
      have h2 := hHitNeg j
      rw [← ht, ← hu'] at h2
      exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne
        (uNeg i) (vNeg i) (vNeg j) h1 h2
    have h1 := hHitNeg i
    have h2 := hHitNeg j
    rw [← ht, ← hk, ← hu'] at h2
    have hv : vNeg i = vNeg j := (S0.hNo_DP_MB_on_top (capBIdx i) (topIdx i) (uNeg i) (vNeg i) h1
      (vNeg j) (h2.symm.trans h1)).symm
    exact hPair_eq_of_vNeg_eq hk (congrArg Subtype.val hv)
  have hUPos_ne_uNeg : ∀ {i j : Idx}, topIdx i = topIdx j → (uPos i).1 ≠ (uNeg j).1 := by
    intro i j ht hu
    have hu' : uPos i = uNeg j := Subtype.ext hu
    have hk : capBIdx i = capBIdx j := by
      by_contra hne
      have h1 := hHitPos i
      have h2 := hHitNeg j
      rw [← ht, ← hu'] at h2
      exact S0.hNo_triple_top_MB_MB (capBIdx i) (capBIdx j) (topIdx i) hne
        (uPos i) (vPos i) (vNeg j) h1 h2
    have h1 := hHitPos i
    have h2 := hHitNeg j
    rw [← ht, ← hk, ← hu'] at h2
    have hv : vPos i = vNeg j := (S0.hNo_DP_MB_on_top (capBIdx i) (topIdx i) (uPos i) (vPos i) h1
      (vNeg j) (h2.symm.trans h1)).symm
    exact hVPos_ne_vNeg hk (congrArg Subtype.val hv)
  -- Finite fibers for `capBIdx` and `topIdx`:
  have hCapB_fib_fin : ∀ k : Qv.Q.S.κ, {i : Idx | capBIdx i = k}.Finite := by
    intro k
    have hT_fin : {t : Extra05TopCapIdx S2_r1 |
        (Set.range (W.M_B k).disc.core ∩ Set.range (S0.topCap0 t).disc.framing).Nonempty}.Finite :=
      bdyV2_lf_finite_inter_compact hTop_lf (isCompact_range (W.M_B k).disc.core.continuous)
    have hfin_set :
        (⋃ t ∈ {t : Extra05TopCapIdx S2_r1 |
            (Set.range (W.M_B k).disc.core ∩ Set.range (S0.topCap0 t).disc.framing).Nonempty},
          (fun p : ClosedD2 × ClosedD2 => (t, p)) ''
            {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2}).Finite :=
      hT_fin.biUnion fun t _ => (S0.hTop0_pair k t).finite.image _
    let f_inj : {i : Idx | capBIdx i = k} → Extra05TopCapIdx S2_r1 × (ClosedD2 × ClosedD2) :=
      fun i => (topIdx i.1, (uPos i.1, vPos i.1))
    have hInj : Function.Injective f_inj := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      apply Subtype.ext
      have hv : (vPos i).1 = (vPos j).1 := congrArg (fun x => x.2.2.1) hEq
      exact hPair_eq_of_vPos_eq (hi.trans hj.symm) hv
    have hImg_sub : Set.range f_inj ⊆
        ⋃ t ∈ {t : Extra05TopCapIdx S2_r1 |
            (Set.range (W.M_B k).disc.core ∩ Set.range (S0.topCap0 t).disc.framing).Nonempty},
          (fun p : ClosedD2 × ClosedD2 => (t, p)) ''
            {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} := by
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hhit := hHitPos i
      rw [hi] at hhit
      exact Set.mem_biUnion
        ⟨(W.M_B k).disc.core (vPos i), ⟨vPos i, rfl⟩,
          (S0.topCap0 (topIdx i)).disc.range_core_subset ⟨uPos i, hhit⟩⟩
        ⟨(uPos i, vPos i), hhit, rfl⟩
    have : Finite (Set.range f_inj) := (hfin_set.subset hImg_sub).to_subtype
    have : Finite {i : Idx | capBIdx i = k} :=
      Finite.of_injective_finite_range hInj
    exact Set.toFinite _
  have hTop_fib_fin : ∀ t : Extra05TopCapIdx S2_r1, {i : Idx | topIdx i = t}.Finite := by
    intro t
    have hK_fin : {k : Qv.Q.S.κ |
        (Set.range (S0.topCap0 t).disc.core ∩ Set.range (W.M_B k).disc.framing).Nonempty}.Finite :=
      bdyV2_lf_finite_inter_compact hMB_lf (isCompact_range (S0.topCap0 t).disc.core.continuous)
    have hfin_set :
        (⋃ k ∈ {k : Qv.Q.S.κ |
            (Set.range (S0.topCap0 t).disc.core ∩ Set.range (W.M_B k).disc.framing).Nonempty},
          (fun p : ClosedD2 × ClosedD2 => (k, p)) ''
            {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2}).Finite :=
      hK_fin.biUnion fun k _ => (S0.hTop0_pair k t).finite.image _
    let f_inj : {i : Idx | topIdx i = t} → Qv.Q.S.κ × (ClosedD2 × ClosedD2) :=
      fun i => (capBIdx i.1, (uPos i.1, vPos i.1))
    have hInj : Function.Injective f_inj := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      apply Subtype.ext
      have hu : (uPos i).1 = (uPos j).1 := congrArg (fun x => x.2.1.1) hEq
      exact hPair_eq_of_uPos_eq (hi.trans hj.symm) hu
    have hImg_sub : Set.range f_inj ⊆
        ⋃ k ∈ {k : Qv.Q.S.κ |
            (Set.range (S0.topCap0 t).disc.core ∩ Set.range (W.M_B k).disc.framing).Nonempty},
          (fun p : ClosedD2 × ClosedD2 => (k, p)) ''
            {q : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core q.1 = (W.M_B k).disc.core q.2} := by
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hhit := hHitPos i
      rw [hi] at hhit
      exact Set.mem_biUnion
        ⟨(S0.topCap0 t).disc.core (uPos i), ⟨uPos i, rfl⟩,
          (W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, hhit.symm⟩⟩
        ⟨(uPos i, vPos i), hhit, rfl⟩
    have : Finite (Set.range f_inj) := (hfin_set.subset hImg_sub).to_subtype
    have : Finite {i : Idx | topIdx i = t} :=
      Finite.of_injective_finite_range hInj
    exact Set.toFinite _
  -- ============================================================================
  -- STEP 2: Simultaneous 2D strip routing on every `W.M_B k` and `S0.topCap0 t`
  -- ============================================================================
  let Z_B_base (k : Qv.Q.S.κ) : Set (Euc 2) :=
    {x : Euc 2 | ∃ v v' : ClosedD2, v.1 = x ∧ v ≠ v' ∧ (W.M_B k).disc.core v = (W.M_B k).disc.core v'} ∪
    {x : Euc 2 | ∃ k' : Qv.Q.S.κ, k' ≠ k ∧ ∃ v v' : ClosedD2, v.1 = x ∧
      (W.M_B k).disc.core v = (W.M_B k').disc.core v'}
  have hZB_fin (k : Qv.Q.S.κ) : (Z_B_base k).Finite := by
    have h1 : {x : Euc 2 | ∃ v v' : ClosedD2, v.1 = x ∧ v ≠ v' ∧
        (W.M_B k).disc.core v = (W.M_B k).disc.core v'}.Finite := by
      refine ((W.hMB_finDP k).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
      rintro x ⟨v, v', rfl, hne, hEq⟩
      exact ⟨(v, v'), ⟨hne, hEq⟩, rfl⟩
    have hK'_fin : {k' : Qv.Q.S.κ |
        (Set.range (W.M_B k).disc.core ∩ Set.range (W.M_B k').disc.framing).Nonempty}.Finite :=
      bdyV2_lf_finite_inter_compact hMB_lf (isCompact_range (W.M_B k).disc.core.continuous)
    have h2 : {x : Euc 2 | ∃ k' : Qv.Q.S.κ, k' ≠ k ∧ ∃ v v' : ClosedD2, v.1 = x ∧
        (W.M_B k).disc.core v = (W.M_B k').disc.core v'}.Finite := by
      let S_c (k' : Qv.Q.S.κ) : Set (Euc 2) :=
        if hne : k ≠ k' then (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
          {uv : ClosedD2 × ClosedD2 | (W.M_B k).disc.core uv.1 = (W.M_B k').disc.core uv.2}
        else ∅
      have hSc_fin (k' : Qv.Q.S.κ) : (S_c k').Finite := by
        dsimp only [S_c]; split_ifs with hne
        · exact (W.hMB_finCross k k' hne).image _
        · exact Set.finite_empty
      refine (hK'_fin.biUnion fun k' _ => hSc_fin k').subset ?_
      rintro x ⟨k', hne, v, v', rfl, hEq⟩
      have hk'_mem : k' ∈ {k' : Qv.Q.S.κ |
          (Set.range (W.M_B k).disc.core ∩ Set.range (W.M_B k').disc.framing).Nonempty} :=
        ⟨(W.M_B k).disc.core v, ⟨v, rfl⟩, (W.M_B k').disc.range_core_subset ⟨v', hEq.symm⟩⟩
      refine Set.mem_biUnion hk'_mem ?_
      dsimp only [S_c]; split_ifs with h
      · exact ⟨(v, v'), hEq, rfl⟩
      · exact absurd hne.symm h
    exact h1.union h2
  let Z_A_base (t : Extra05TopCapIdx S2_r1) : Set (Euc 2) :=
    {x : Euc 2 | ∃ u u' : ClosedD2, u.1 = x ∧ u ≠ u' ∧ (S0.topCap0 t).disc.core u = (S0.topCap0 t).disc.core u'} ∪
    {x : Euc 2 | ∃ t' : Extra05TopCapIdx S2_r1, t' ≠ t ∧ ∃ u u' : ClosedD2, u.1 = x ∧
      (S0.topCap0 t).disc.core u = (S0.topCap0 t').disc.core u'}
  have hZA_fin (t : Extra05TopCapIdx S2_r1) : (Z_A_base t).Finite := by
    have h1 : {x : Euc 2 | ∃ u u' : ClosedD2, u.1 = x ∧ u ≠ u' ∧
        (S0.topCap0 t).disc.core u = (S0.topCap0 t).disc.core u'}.Finite := by
      refine ((S0.hTop0_finDP t).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
      rintro x ⟨u, u', rfl, hne, hEq⟩
      exact ⟨(u, u'), ⟨hne, hEq⟩, rfl⟩
    have hT'_fin : {t' : Extra05TopCapIdx S2_r1 |
        (Set.range (S0.topCap0 t).disc.core ∩ Set.range (S0.topCap0 t').disc.framing).Nonempty}.Finite :=
      bdyV2_lf_finite_inter_compact hTop_lf (isCompact_range (S0.topCap0 t).disc.core.continuous)
    have h2 : {x : Euc 2 | ∃ t' : Extra05TopCapIdx S2_r1, t' ≠ t ∧ ∃ u u' : ClosedD2, u.1 = x ∧
        (S0.topCap0 t).disc.core u = (S0.topCap0 t').disc.core u'}.Finite := by
      let S_c (t' : Extra05TopCapIdx S2_r1) : Set (Euc 2) :=
        if hne : t ≠ t' then (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
          {uv : ClosedD2 × ClosedD2 | (S0.topCap0 t).disc.core uv.1 = (S0.topCap0 t').disc.core uv.2}
        else ∅
      have hSc_fin (t' : Extra05TopCapIdx S2_r1) : (S_c t').Finite := by
        dsimp only [S_c]; split_ifs with hne
        · exact (S0.hTop0_finCross t t' hne).image _
        · exact Set.finite_empty
      refine (hT'_fin.biUnion fun t' _ => hSc_fin t').subset ?_
      rintro x ⟨t', hne, u, u', rfl, hEq⟩
      have ht'_mem : t' ∈ {t' : Extra05TopCapIdx S2_r1 |
          (Set.range (S0.topCap0 t).disc.core ∩ Set.range (S0.topCap0 t').disc.framing).Nonempty} :=
        ⟨(S0.topCap0 t).disc.core u, ⟨u, rfl⟩, (S0.topCap0 t').disc.range_core_subset ⟨u', hEq.symm⟩⟩
      refine Set.mem_biUnion ht'_mem ?_
      dsimp only [S_c]; split_ifs with h
      · exact ⟨(u, u'), hEq, rfl⟩
      · exact absurd hne.symm h
    exact h1.union h2
  -- Route strips on each `W.M_B k`:
  have hRouteB (k : Qv.Q.S.κ) :
      ∃ (ΦB : {i : Idx // capBIdx i = k} → (Euc 2 ≃ₜ Euc 2)) (εB : ℝ)
        (KB : {i : Idx // capBIdx i = k} → Set (Euc 2)),
        0 < εB ∧ εB ≤ 1 / 8 ∧
        (∀ i, ContDiff ℝ ∞ (ΦB i)) ∧ (∀ i, ContDiff ℝ ∞ (ΦB i).symm) ∧
        (∀ i, ΦB i (WithLp.toLp 2 ![0, 0]) = (vNeg i.1).1) ∧
        (∀ i, ΦB i (WithLp.toLp 2 ![1, 0]) = (vPos i.1).1) ∧
        (∀ i, IsCompact (KB i)) ∧
        (∀ i, KB i ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ i, Disjoint (KB i) (Z_B_base k)) ∧
        Pairwise (fun i j => Disjoint (KB i) (KB j)) ∧
        (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-εB) (1 + εB) → |s 1| ≤ εB → ΦB i s ∈ KB i) := by
    let fs := (hCapB_fib_fin k).toFinset
    let e : Fin fs.card ≃ {i : Idx // capBIdx i = k} :=
      fs.equivFin.symm.trans
        { toFun := fun x => ⟨x.1, (hCapB_fib_fin k).mem_toFinset.mp x.2⟩
          invFun := fun x => ⟨x.1, (hCapB_fib_fin k).mem_toFinset.mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let a : Fin fs.card → Euc 2 := fun n => (vNeg (e n).1).1
    let b : Fin fs.card → Euc 2 := fun n => (vPos (e n).1).1
    obtain ⟨Φ', εB, K', hεB0, hεBle, hcd, hinv, ha, hb, hKc, hKsub, hKZ, hKpw, hStr⟩ :=
      exists_disjoint_2d_strips_in_ball (R := 1 / 2) (by norm_num) fs.card a b (hZB_fin k)
        (fun n => by
          have hN := hHitNeg (e n).1
          rw [(e n).2] at hN
          have hP := hHitPos (e n).1
          rw [(e n).2] at hP
          have h1 := S0.hTop0_hit_inner k (topIdx (e n).1) (uNeg (e n).1) (vNeg (e n).1) hN
          have h2 := S0.hTop0_hit_inner k (topIdx (e n).1) (uPos (e n).1) (vPos (e n).1) hP
          exact ⟨mem_ball_zero_iff.mpr h1.2, mem_ball_zero_iff.mpr h2.2⟩)
        (fun n => by
          have hnot (u v : ClosedD2) (hEq : (S0.topCap0 (topIdx (e n).1)).disc.core u = (W.M_B k).disc.core v) :
              v.1 ∉ Z_B_base k := by
            rintro (⟨w, w', hw, hne, hww'⟩ | ⟨k', hk', w, w', hw, hww'⟩)
            · have hwv : w = v := Subtype.ext hw
              subst hwv
              exact hne (S0.hNo_DP_MB_on_top k (topIdx (e n).1) u w hEq w' hww'.symm).symm
            · have hwv : w = v := Subtype.ext hw
              subst hwv
              exact S0.hNo_triple_top_MB_MB k k' (topIdx (e n).1) hk'.symm u w w' hEq (hEq.trans hww')
          have hN := hHitNeg (e n).1
          rw [(e n).2] at hN
          have hP := hHitPos (e n).1
          rw [(e n).2] at hP
          exact ⟨hnot _ _ hN, hnot _ _ hP⟩)
        (fun m n hEq => hVPos_ne_vNeg ((e n).2.trans (e m).2.symm) hEq.symm)
        (fun m n hmn =>
          ⟨fun hEq => hmn (e.injective (Subtype.ext (hPair_eq_of_vNeg_eq ((e m).2.trans (e n).2.symm) hEq))),
           fun hEq => hmn (e.injective (Subtype.ext (hPair_eq_of_vPos_eq ((e m).2.trans (e n).2.symm) hEq)))⟩)
    exact ⟨fun i => Φ' (e.symm i), εB, fun i => K' (e.symm i), hεB0, hεBle,
      fun i => hcd _, fun i => hinv _,
      fun i => by simpa [a] using ha (e.symm i),
      fun i => by simpa [b] using hb (e.symm i),
      fun i => hKc _, fun i => hKsub _, fun i => hKZ _,
      fun i j hij => hKpw (fun h => hij (e.symm.injective h)),
      fun i s hs0 hs1 => hStr (e.symm i) s hs0 hs1⟩
  choose ΦB_fam εB_fam KB_fam hεB0_fam hεBle_fam hΦB_cd_fam hΦB_inv_fam hΦB_0_fam hΦB_1_fam
    hKB_cpt_fam hKB_sub_fam hKB_Z_fam hKB_pw_fam hStrB_fam using hRouteB
  -- Route strips on each `S0.topCap0 t`:
  have hRouteA (t : Extra05TopCapIdx S2_r1) :
      ∃ (ΦA : {i : Idx // topIdx i = t} → (Euc 2 ≃ₜ Euc 2)) (εA : ℝ)
        (KA : {i : Idx // topIdx i = t} → Set (Euc 2)),
        0 < εA ∧ εA ≤ 1 / 8 ∧
        (∀ i, ContDiff ℝ ∞ (ΦA i)) ∧ (∀ i, ContDiff ℝ ∞ (ΦA i).symm) ∧
        (∀ i, ΦA i (WithLp.toLp 2 ![0, 0]) = (uNeg i.1).1) ∧
        (∀ i, ΦA i (WithLp.toLp 2 ![1, 0]) = (uPos i.1).1) ∧
        (∀ i, IsCompact (KA i)) ∧
        (∀ i, KA i ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ i, Disjoint (KA i) (Z_A_base t)) ∧
        Pairwise (fun i j => Disjoint (KA i) (KA j)) ∧
        (∀ i (s : Euc 2), s 0 ∈ Set.Icc (-εA) (1 + εA) → |s 1| ≤ εA → ΦA i s ∈ KA i) := by
    let fs := (hTop_fib_fin t).toFinset
    let e : Fin fs.card ≃ {i : Idx // topIdx i = t} :=
      fs.equivFin.symm.trans
        { toFun := fun x => ⟨x.1, (hTop_fib_fin t).mem_toFinset.mp x.2⟩
          invFun := fun x => ⟨x.1, (hTop_fib_fin t).mem_toFinset.mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let a : Fin fs.card → Euc 2 := fun n => (uNeg (e n).1).1
    let b : Fin fs.card → Euc 2 := fun n => (uPos (e n).1).1
    obtain ⟨Φ', εA, K', hεA0, hεAle, hcd, hinv, ha, hb, hKc, hKsub, hKZ, hKpw, hStr⟩ :=
      exists_disjoint_2d_strips_in_ball (R := 1 / 2) (by norm_num) fs.card a b (hZA_fin t)
        (fun n => by
          have hN := hHitNeg (e n).1
          rw [(e n).2] at hN
          have hP := hHitPos (e n).1
          rw [(e n).2] at hP
          have h1 := S0.hTop0_hit_inner (capBIdx (e n).1) t (uNeg (e n).1) (vNeg (e n).1) hN
          have h2 := S0.hTop0_hit_inner (capBIdx (e n).1) t (uPos (e n).1) (vPos (e n).1) hP
          exact ⟨mem_ball_zero_iff.mpr h1.1, mem_ball_zero_iff.mpr h2.1⟩)
        (fun n => by
          have hnot (u v : ClosedD2) (hEq : (S0.topCap0 t).disc.core u = (W.M_B (capBIdx (e n).1)).disc.core v) :
              u.1 ∉ Z_A_base t := by
            rintro (⟨w, w', hw, hne, hww'⟩ | ⟨t', ht', w, w', hw, hww'⟩)
            · have hwu : w = u := Subtype.ext hw
              subst hwu
              exact hne (S0.hNo_DP_top_on_MB (capBIdx (e n).1) t w v hEq w' hww'.symm).symm
            · have hwu : w = u := Subtype.ext hw
              subst hwu
              exact S0.hNo_triple_top_top_MB (capBIdx (e n).1) t t' ht'.symm w w' v hEq (hww'.symm.trans hEq)
          have hN := hHitNeg (e n).1
          rw [(e n).2] at hN
          have hP := hHitPos (e n).1
          rw [(e n).2] at hP
          exact ⟨hnot _ _ hN, hnot _ _ hP⟩)
        (fun m n hEq => hUPos_ne_uNeg ((e n).2.trans (e m).2.symm) hEq.symm)
        (fun m n hmn =>
          ⟨fun hEq => hmn (e.injective (Subtype.ext (hPair_eq_of_uNeg_eq ((e m).2.trans (e n).2.symm) hEq))),
           fun hEq => hmn (e.injective (Subtype.ext (hPair_eq_of_uPos_eq ((e m).2.trans (e n).2.symm) hEq)))⟩)
    exact ⟨fun i => Φ' (e.symm i), εA, fun i => K' (e.symm i), hεA0, hεAle,
      fun i => hcd _, fun i => hinv _,
      fun i => by simpa [a] using ha (e.symm i),
      fun i => by simpa [b] using hb (e.symm i),
      fun i => hKc _, fun i => hKsub _, fun i => hKZ _,
      fun i j hij => hKpw (fun h => hij (e.symm.injective h)),
      fun i s hs0 hs1 => hStr (e.symm i) s hs0 hs1⟩
  choose ΦA_fam εA_fam KA_fam hεA0_fam hεAle_fam hΦA_cd_fam hΦA_inv_fam hΦA_0_fam hΦA_1_fam
    hKA_cpt_fam hKA_sub_fam hKA_Z_fam hKA_pw_fam hStrA_fam using hRouteA
  -- Shorthands indexed directly by `i : Idx`:
  let ΦB_raw : Idx → (Euc 2 ≃ₜ Euc 2) := fun i => ΦB_fam (capBIdx i) ⟨i, rfl⟩
  let ΦA_raw : Idx → (Euc 2 ≃ₜ Euc 2) := fun i => ΦA_fam (topIdx i) ⟨i, rfl⟩
  let εB : Idx → ℝ := fun i => εB_fam (capBIdx i)
  let εA : Idx → ℝ := fun i => εA_fam (topIdx i)
  let KB : Idx → Set (Euc 2) := fun i => KB_fam (capBIdx i) ⟨i, rfl⟩
  let KA : Idx → Set (Euc 2) := fun i => KA_fam (topIdx i) ⟨i, rfl⟩
  -- ============================================================================
  -- STEP 3: Pairwise-disjoint Voronoi open separation of strip envelopes `K_arcs i`
  -- ============================================================================
  let K_arcs (i : Idx) : Set M :=
    (discCoreMap4D (W.M_B (capBIdx i)).disc '' KB i) ∪
    (discCoreMap4D (S0.topCap0 (topIdx i)).disc '' KA i)
  have hBcore_cont (k : Qv.Q.S.κ) : Continuous (discCoreMap4D (W.M_B k).disc) :=
    (W.M_B k).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hAcore_cont (t : Extra05TopCapIdx S2_r1) : Continuous (discCoreMap4D (S0.topCap0 t).disc) :=
    (S0.topCap0 t).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hKarcs_cpt (i : Idx) : IsCompact (K_arcs i) :=
    ((hKB_cpt_fam (capBIdx i) ⟨i, rfl⟩).image (hBcore_cont (capBIdx i))).union
      ((hKA_cpt_fam (topIdx i) ⟨i, rfl⟩).image (hAcore_cont (topIdx i)))
  have hKarcs_ne (i : Idx) : (K_arcs i).Nonempty := by
    refine ⟨discCoreMap4D (W.M_B (capBIdx i)).disc (vPos i).1, Or.inl ?_⟩
    refine ⟨(vPos i).1, ?_, rfl⟩
    rw [← hΦB_1_fam (capBIdx i) ⟨i, rfl⟩]
    exact hStrB_fam (capBIdx i) ⟨i, rfl⟩ (WithLp.toLp 2 ![1, 0])
      ⟨by change -εB i ≤ 1; linarith [hεB0_fam (capBIdx i)],
       by change (1 : ℝ) ≤ 1 + εB i; linarith [hεB0_fam (capBIdx i)]⟩
      (by simp [(hεB0_fam (capBIdx i)).le])
  have hB_in_core (i : Idx) {x : Euc 2} (hx : x ∈ KB i) :
      ∃ v : ClosedD2, v.1 = x ∧ ‖(v : Euc 2)‖ < 1 / 2 ∧
        discCoreMap4D (W.M_B (capBIdx i)).disc x = (W.M_B (capBIdx i)).disc.core v := by
    have hlt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_sub_fam (capBIdx i) ⟨i, rfl⟩ hx)
    let v : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr (by linarith)⟩
    exact ⟨v, rfl, hlt, discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc v⟩
  have hA_in_core (i : Idx) {x : Euc 2} (hx : x ∈ KA i) :
      ∃ u : ClosedD2, u.1 = x ∧ ‖(u : Euc 2)‖ < 1 / 2 ∧
        discCoreMap4D (S0.topCap0 (topIdx i)).disc x = (S0.topCap0 (topIdx i)).disc.core u := by
    have hlt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_sub_fam (topIdx i) ⟨i, rfl⟩ hx)
    let u : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr (by linarith)⟩
    exact ⟨u, rfl, hlt, discCoreMap4D_eq_core (S0.topCap0 (topIdx i)).disc u⟩
  have hKarcs_pw : Pairwise fun i j : Idx => Disjoint (K_arcs i) (K_arcs j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    rcases hyi with ⟨x₁, hx₁, rfl⟩ | ⟨x₁, hx₁, rfl⟩
    · obtain ⟨v₁, rfl, _, hEq1⟩ := hB_in_core i hx₁
      rcases hyj with ⟨x₂, hx₂, hEq⟩ | ⟨x₂, hx₂, hEq⟩
      · obtain ⟨v₂, rfl, _, hEq2⟩ := hB_in_core j hx₂
        rw [hEq1, hEq2] at hEq
        by_cases hk : capBIdx i = capBIdx j
        · have hveq : v₁ = v₂ := by
            by_contra hne
            have hEq' : (W.M_B (capBIdx i)).disc.core v₁ = (W.M_B (capBIdx i)).disc.core v₂ := by
              rw [← hk] at hEq; exact hEq.symm
            exact Set.disjoint_left.mp (hKB_Z_fam (capBIdx i) ⟨i, rfl⟩) hx₁
              (Or.inl ⟨v₁, v₂, rfl, hne, hEq'⟩)
          subst hveq
          have hdisj := hKB_pw_fam (capBIdx i)
            (show (⟨i, rfl⟩ : {a : Idx // capBIdx a = capBIdx i}) ≠ ⟨j, hk.symm⟩ from
              fun h => hij (congrArg Subtype.val h))
          have hx₂' : v₁.1 ∈ KB_fam (capBIdx i) ⟨j, hk.symm⟩ := by
            have : ∀ (k' : Qv.Q.S.κ) (h : capBIdx j = k') (hx : v₁.1 ∈ KB_fam (capBIdx j) ⟨j, rfl⟩),
                v₁.1 ∈ KB_fam k' ⟨j, h⟩ := by
              intro k' h hx; subst h; exact hx
            exact this (capBIdx i) hk.symm hx₂
          exact Set.disjoint_left.mp hdisj hx₁ hx₂'
        · exact Set.disjoint_left.mp (hKB_Z_fam (capBIdx i) ⟨i, rfl⟩) hx₁
            (Or.inr ⟨capBIdx j, Ne.symm hk, v₁, v₂, rfl, hEq.symm⟩)
      · obtain ⟨u₂, rfl, _, hEq2⟩ := hA_in_core j hx₂
        rw [hEq1, hEq2] at hEq
        obtain ⟨l, hlt, hlk, huv⟩ := hCoverHits (capBIdx i) (topIdx j) u₂ v₁ hEq
        have hv_in_l : v₁.1 ∈ KB_fam (capBIdx i) ⟨l, hlk⟩ := by
          have hmem_self : v₁.1 ∈ KB_fam (capBIdx l) ⟨l, rfl⟩ := by
            rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rw [← hΦB_1_fam (capBIdx l) ⟨l, rfl⟩]
              exact hStrB_fam (capBIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![1, 0])
                ⟨by change -εB l ≤ 1; linarith [hεB0_fam (capBIdx l)],
                 by change (1 : ℝ) ≤ 1 + εB l; linarith [hεB0_fam (capBIdx l)]⟩
                (by simp [(hεB0_fam (capBIdx l)).le])
            · rw [← hΦB_0_fam (capBIdx l) ⟨l, rfl⟩]
              exact hStrB_fam (capBIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![0, 0])
                ⟨by change -εB l ≤ 0; linarith [hεB0_fam (capBIdx l)],
                 by change (0 : ℝ) ≤ 1 + εB l; linarith [hεB0_fam (capBIdx l)]⟩
                (by simp [(hεB0_fam (capBIdx l)).le])
          have : ∀ (k' : Qv.Q.S.κ) (h : capBIdx l = k') (hx : v₁.1 ∈ KB_fam (capBIdx l) ⟨l, rfl⟩),
              v₁.1 ∈ KB_fam k' ⟨l, h⟩ := by
            intro k' h hx; subst h; exact hx
          exact this (capBIdx i) hlk hmem_self
        by_cases hli : l = i
        · subst hli
          have hu_in_l : u₂.1 ∈ KA_fam (topIdx j) ⟨l, hlt⟩ := by
            have hmem_self : u₂.1 ∈ KA_fam (topIdx l) ⟨l, rfl⟩ := by
              rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · rw [← hΦA_1_fam (topIdx l) ⟨l, rfl⟩]
                exact hStrA_fam (topIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![1, 0])
                  ⟨by change -εA l ≤ 1; linarith [hεA0_fam (topIdx l)],
                   by change (1 : ℝ) ≤ 1 + εA l; linarith [hεA0_fam (topIdx l)]⟩
                  (by simp [(hεA0_fam (topIdx l)).le])
              · rw [← hΦA_0_fam (topIdx l) ⟨l, rfl⟩]
                exact hStrA_fam (topIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![0, 0])
                  ⟨by change -εA l ≤ 0; linarith [hεA0_fam (topIdx l)],
                   by change (0 : ℝ) ≤ 1 + εA l; linarith [hεA0_fam (topIdx l)]⟩
                  (by simp [(hεA0_fam (topIdx l)).le])
            have : ∀ (t' : Extra05TopCapIdx S2_r1) (h : topIdx l = t') (hx : u₂.1 ∈ KA_fam (topIdx l) ⟨l, rfl⟩),
                u₂.1 ∈ KA_fam t' ⟨l, h⟩ := by
              intro t' h hx; subst h; exact hx
            exact this (topIdx j) hlt hmem_self
          have hdisj := hKA_pw_fam (topIdx j)
            (show (⟨l, hlt⟩ : {a : Idx // topIdx a = topIdx j}) ≠ ⟨j, rfl⟩ from
              fun h => hij (congrArg Subtype.val h))
          exact Set.disjoint_left.mp hdisj hu_in_l hx₂
        · have hdisj := hKB_pw_fam (capBIdx i)
            (show (⟨i, rfl⟩ : {a : Idx // capBIdx a = capBIdx i}) ≠ ⟨l, hlk⟩ from
              fun h => hli (congrArg Subtype.val h).symm)
          exact Set.disjoint_left.mp hdisj hx₁ hv_in_l
    · obtain ⟨u₁, rfl, _, hEq1⟩ := hA_in_core i hx₁
      rcases hyj with ⟨x₂, hx₂, hEq⟩ | ⟨x₂, hx₂, hEq⟩
      · obtain ⟨v₂, rfl, _, hEq2⟩ := hB_in_core j hx₂
        rw [hEq1, hEq2] at hEq
        obtain ⟨l, hlt, hlk, huv⟩ := hCoverHits (capBIdx j) (topIdx i) u₁ v₂ hEq.symm
        have hu_in_l : u₁.1 ∈ KA_fam (topIdx i) ⟨l, hlt⟩ := by
          have hmem_self : u₁.1 ∈ KA_fam (topIdx l) ⟨l, rfl⟩ := by
            rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [← hΦA_1_fam (topIdx l) ⟨l, rfl⟩]
              exact hStrA_fam (topIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![1, 0])
                ⟨by change -εA l ≤ 1; linarith [hεA0_fam (topIdx l)],
                 by change (1 : ℝ) ≤ 1 + εA l; linarith [hεA0_fam (topIdx l)]⟩
                (by simp [(hεA0_fam (topIdx l)).le])
            · rw [← hΦA_0_fam (topIdx l) ⟨l, rfl⟩]
              exact hStrA_fam (topIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![0, 0])
                ⟨by change -εA l ≤ 0; linarith [hεA0_fam (topIdx l)],
                 by change (0 : ℝ) ≤ 1 + εA l; linarith [hεA0_fam (topIdx l)]⟩
                (by simp [(hεA0_fam (topIdx l)).le])
          have : ∀ (t' : Extra05TopCapIdx S2_r1) (h : topIdx l = t') (hx : u₁.1 ∈ KA_fam (topIdx l) ⟨l, rfl⟩),
              u₁.1 ∈ KA_fam t' ⟨l, h⟩ := by
            intro t' h hx; subst h; exact hx
          exact this (topIdx i) hlt hmem_self
        by_cases hli : l = i
        · subst hli
          have hv_in_l : v₂.1 ∈ KB_fam (capBIdx j) ⟨l, hlk⟩ := by
            have hmem_self : v₂.1 ∈ KB_fam (capBIdx l) ⟨l, rfl⟩ := by
              rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · rw [← hΦB_1_fam (capBIdx l) ⟨l, rfl⟩]
                exact hStrB_fam (capBIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![1, 0])
                  ⟨by change -εB l ≤ 1; linarith [hεB0_fam (capBIdx l)],
                   by change (1 : ℝ) ≤ 1 + εB l; linarith [hεB0_fam (capBIdx l)]⟩
                  (by simp [(hεB0_fam (capBIdx l)).le])
              · rw [← hΦB_0_fam (capBIdx l) ⟨l, rfl⟩]
                exact hStrB_fam (capBIdx l) ⟨l, rfl⟩ (WithLp.toLp 2 ![0, 0])
                  ⟨by change -εB l ≤ 0; linarith [hεB0_fam (capBIdx l)],
                   by change (0 : ℝ) ≤ 1 + εB l; linarith [hεB0_fam (capBIdx l)]⟩
                  (by simp [(hεB0_fam (capBIdx l)).le])
            have : ∀ (k' : Qv.Q.S.κ) (h : capBIdx l = k') (hx : v₂.1 ∈ KB_fam (capBIdx l) ⟨l, rfl⟩),
                v₂.1 ∈ KB_fam k' ⟨l, h⟩ := by
              intro k' h hx; subst h; exact hx
            exact this (capBIdx j) hlk hmem_self
          have hdisj := hKB_pw_fam (capBIdx j)
            (show (⟨l, hlk⟩ : {a : Idx // capBIdx a = capBIdx j}) ≠ ⟨j, rfl⟩ from
              fun h => hij (congrArg Subtype.val h))
          exact Set.disjoint_left.mp hdisj hv_in_l hx₂
        · have hdisj := hKA_pw_fam (topIdx i)
            (show (⟨i, rfl⟩ : {a : Idx // topIdx a = topIdx i}) ≠ ⟨l, hlt⟩ from
              fun h => hli (congrArg Subtype.val h).symm)
          exact Set.disjoint_left.mp hdisj hx₁ hu_in_l
      · obtain ⟨u₂, rfl, _, hEq2⟩ := hA_in_core j hx₂
        rw [hEq1, hEq2] at hEq
        by_cases ht : topIdx i = topIdx j
        · have hueq : u₁ = u₂ := by
            by_contra hne
            have hEq' : (S0.topCap0 (topIdx i)).disc.core u₁ = (S0.topCap0 (topIdx i)).disc.core u₂ := by
              rw [← ht] at hEq; exact hEq.symm
            exact Set.disjoint_left.mp (hKA_Z_fam (topIdx i) ⟨i, rfl⟩) hx₁
              (Or.inl ⟨u₁, u₂, rfl, hne, hEq'⟩)
          subst hueq
          have hdisj := hKA_pw_fam (topIdx i)
            (show (⟨i, rfl⟩ : {a : Idx // topIdx a = topIdx i}) ≠ ⟨j, ht.symm⟩ from
              fun h => hij (congrArg Subtype.val h))
          have hx₂' : u₁.1 ∈ KA_fam (topIdx i) ⟨j, ht.symm⟩ := by
            have : ∀ (t' : Extra05TopCapIdx S2_r1) (h : topIdx j = t') (hx : u₁.1 ∈ KA_fam (topIdx j) ⟨j, rfl⟩),
                u₁.1 ∈ KA_fam t' ⟨j, h⟩ := by
              intro t' h hx; subst h; exact hx
            exact this (topIdx i) ht.symm hx₂
          exact Set.disjoint_left.mp hdisj hx₁ hx₂'
        · exact Set.disjoint_left.mp (hKA_Z_fam (topIdx i) ⟨i, rfl⟩) hx₁
            (Or.inr ⟨topIdx j, Ne.symm ht, u₁, u₂, rfl, hEq.symm⟩)
  have hKarcs_lf : LocallyFinite K_arcs := by
    have hB_lf : LocallyFinite (fun i : Idx => discCoreMap4D (W.M_B (capBIdx i)).disc '' KB i) :=
      bdyV2_locallyFinite_of_fiber_finite hMB_lf capBIdx hCapB_fib_fin fun i => by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨v, _, _, hEq⟩ := hB_in_core i hx
        rw [hEq]; exact (W.M_B (capBIdx i)).disc.range_core_subset ⟨v, rfl⟩
    have hA_lf : LocallyFinite (fun i : Idx => discCoreMap4D (S0.topCap0 (topIdx i)).disc '' KA i) :=
      bdyV2_locallyFinite_of_fiber_finite hTop_lf topIdx hTop_fib_fin fun i => by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, _, _, hEq⟩ := hA_in_core i hx
        rw [hEq]; exact (S0.topCap0 (topIdx i)).disc.range_core_subset ⟨u, rfl⟩
    intro x
    obtain ⟨U₁, hU₁, hf₁⟩ := hB_lf x
    obtain ⟨U₂, hU₂, hf₂⟩ := hA_lf x
    refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hf₁.union hf₂).subset ?_⟩
    rintro i ⟨y, hyB | hyA, hy1, hy2⟩
    · exact Or.inl ⟨y, hyB, hy1⟩
    · exact Or.inr ⟨y, hyA, hy2⟩
  obtain ⟨V_vor, hVvor_open, hVvor_sub, hVvor_pw⟩ :=
    r2b_voronoi_open_sep K_arcs hKarcs_cpt hKarcs_ne hKarcs_pw hKarcs_lf
  -- ============================================================================
  -- STEP 4: Build tight raw framed Whitney discs per pair `i : Idx` via `R2B_02`
  -- ============================================================================
  have hKobs_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
  have hS1obs_cl : IsClosed (s32cStage1Obstacle Qv hLift S1 S2_r1) :=
    s32c_stage1Obstacle_isClosed Qv hLift S1 S2_r1
  have hη_1lip := s32c_r2Whit_one_lipschitz η_fill
  have hEach (i : Idx) :
      ∃ (φ_F φ_G : Euc 2 ≃ₜ Euc 2) (δ_s ρ_c : ℝ) (Φ_col : Euc4 → M)
        (W_r : FramedWhitneyDiscOnCollar4D r
          (r2bScaleRadius (1 / 4) (by norm_num) (extra05_r2WhitRadius η_fill))
          (v0Stage4Obs Qv) ρ_c Φ_col),
        0 < δ_s ∧ δ_s < ρ_c / 4 ∧ 0 < ρ_c ∧ ρ_c < 1 / 4 ∧
        ContDiff ℝ ∞ φ_F ∧ ContDiff ℝ ∞ φ_F.symm ∧
        ContDiff ℝ ∞ φ_G ∧ ContDiff ℝ ∞ φ_G.symm ∧
        φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
        φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1 ∧
        (∀ s t : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
          φ_F (WithLp.toLp 2 ![s, t]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_B_base (capBIdx i)) ∧
        (∀ t s : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
          φ_G (WithLp.toLp 2 ![t, s]) ∈ Metric.ball (0 : Euc 2) (1 / 2) \ Z_A_base (topIdx i)) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
        Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
        (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
        Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ V_vor i ∧
        Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (v0Stage4Obs Qv) ∧
        Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
        (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
          dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
            (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r ((W.M_B (capBIdx i)).disc.core (vPos i)))) ∧
        (∀ s t : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
          Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
            discCoreMap4D (W.M_B (capBIdx i)).disc (φ_F (WithLp.toLp 2 ![s, t]))) ∧
        (∀ t s : ℝ, |s| ≤ 1 + δ_s → |t| ≤ δ_s →
          Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
            discCoreMap4D (S0.topCap0 (topIdx i)).disc (φ_G (WithLp.toLp 2 ![t, s]))) ∧
        (∀ y ∈ W_r.Ψ_W '' Metric.thickening W_r.r_W parabLens4D,
          dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
            (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r ((W.M_B (capBIdx i)).disc.core (vPos i)))) ∧
        (∀ j : Fin (probe i).B_pr,
          ∀ p ∈ lensInnerMap W_r.ε '' Metric.closedBall (0 : Euc 2) (1 - W_r.ε ^ 2 / 4),
          ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 W_r.wCore ((probe i).surf j) p u) ∧
        (∀ p ∈ lensInnerMap W_r.ε '' Metric.closedBall (0 : Euc 2) (1 - W_r.ε ^ 2 / 4),
          W_r.wCore p ∉ (probe i).P_pts) ∧
        (∀ c : Fin (probe i).C_pr,
          ∀ p ∈ lensInnerMap W_r.ε '' Metric.closedBall (0 : Euc 2) (1 - W_r.ε ^ 2 / 4),
          ∀ s ∈ (probe i).K_c c, W_r.wCore p ≠ (probe i).curve c s) := by
    let k := capBIdx i
    let t := topIdx i
    let p₀ : M := (W.M_B k).disc.core (vPos i)
    let V_shell : Set M :=
      {y : M | dist (r p₀) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}
    have hVshell_open : IsOpen V_shell :=
      isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
    let U_col : Set M := V_vor i ∩ V_shell ∩ (v0Stage4Obs Qv)ᶜ ∩ (s32cStage1Obstacle Qv hLift S1 S2_r1)ᶜ
    have hUcol_open : IsOpen U_col :=
      (((hVvor_open i).inter hVshell_open).inter hKobs_cl.isOpen_compl).inter hS1obs_cl.isOpen_compl
    have hr1_eq : chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) (r p₀) =
        extra05_r2WhitRadius η_fill (r p₀) / 12 := by
      rw [chainControlRadius_eq_div_of_one_lipschitz _ hη_1lip]; norm_num
    have hB_in_shell (v : ClosedD2) : (W.M_B k).disc.core v ∈ V_shell := by
      have h := W.validMB.hSmall k p₀ ((W.M_B k).disc.range_core_subset ⟨vPos i, rfl⟩)
        ((W.M_B k).disc.core v) ((W.M_B k).disc.range_core_subset ⟨v, rfl⟩)
      change dist (r p₀) (r ((W.M_B k).disc.core v)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)
      have hR : 0 < extra05_r2WhitRadius η_fill (r p₀) := (extra05_r2WhitRadius η_fill).pos _
      change dist (r p₀) (r ((W.M_B k).disc.core v)) <
        chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) (r p₀) at h
      rw [hr1_eq] at h; linarith
    have hA_in_shell (u : ClosedD2) : (S0.topCap0 t).disc.core u ∈ V_shell := by
      have h := S0.hTop0_small t p₀ ((S0.topCap0 t).disc.range_core_subset ⟨uPos i, hHitPos i⟩)
        ((S0.topCap0 t).disc.core u) ((S0.topCap0 t).disc.range_core_subset ⟨u, rfl⟩)
      change dist (r p₀) (r ((S0.topCap0 t).disc.core u)) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)
      have hR : 0 < extra05_r2WhitRadius η_fill (r p₀) := (extra05_r2WhitRadius η_fill).pos _
      change dist (r p₀) (r ((S0.topCap0 t).disc.core u)) <
        chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) (r p₀) at h
      rw [hr1_eq] at h; linarith
    -- Pair-specific excluded point sets `Z_B_i`, `Z_A_i` (adding all other pair endpoints):
    let Z_B_i : Set (Euc 2) :=
      Z_B_base k ∪ {x : Euc 2 | ∃ j : Idx, j ≠ i ∧ capBIdx j = k ∧ (x = (vPos j).1 ∨ x = (vNeg j).1)}
    let Z_A_i : Set (Euc 2) :=
      Z_A_base t ∪ {x : Euc 2 | ∃ j : Idx, j ≠ i ∧ topIdx j = t ∧ (x = (uPos j).1 ∨ x = (uNeg j).1)}
    have hKB_disj_ZBi : Disjoint (KB i) Z_B_i := by
      refine Disjoint.union_right (hKB_Z_fam k ⟨i, rfl⟩) ?_
      rw [Set.disjoint_left]; rintro x hx ⟨j, hji, hjk, rfl | rfl⟩
      · have hmem : (vPos j).1 ∈ KB_fam k ⟨j, hjk⟩ := by
          have hs : (vPos j).1 ∈ KB_fam (capBIdx j) ⟨j, rfl⟩ := by
            rw [← hΦB_1_fam (capBIdx j) ⟨j, rfl⟩]
            exact hStrB_fam (capBIdx j) ⟨j, rfl⟩ (WithLp.toLp 2 ![1, 0])
              ⟨by change -εB j ≤ 1; linarith [hεB0_fam (capBIdx j)],
               by change (1 : ℝ) ≤ 1 + εB j; linarith [hεB0_fam (capBIdx j)]⟩
              (by simp [(hεB0_fam (capBIdx j)).le])
          have : ∀ (k' : Qv.Q.S.κ) (h : capBIdx j = k') (h' : (vPos j).1 ∈ KB_fam (capBIdx j) ⟨j, rfl⟩),
              (vPos j).1 ∈ KB_fam k' ⟨j, h⟩ := by intro k' h h'; subst h; exact h'
          exact this k hjk hs
        exact Set.disjoint_left.mp (hKB_pw_fam k (show (⟨i, rfl⟩ : {a : Idx // capBIdx a = k}) ≠ ⟨j, hjk⟩ from
          fun h => hji (congrArg Subtype.val h).symm)) hx hmem
      · have hmem : (vNeg j).1 ∈ KB_fam k ⟨j, hjk⟩ := by
          have hs : (vNeg j).1 ∈ KB_fam (capBIdx j) ⟨j, rfl⟩ := by
            rw [← hΦB_0_fam (capBIdx j) ⟨j, rfl⟩]
            exact hStrB_fam (capBIdx j) ⟨j, rfl⟩ (WithLp.toLp 2 ![0, 0])
              ⟨by change -εB j ≤ 0; linarith [hεB0_fam (capBIdx j)],
               by change (0 : ℝ) ≤ 1 + εB j; linarith [hεB0_fam (capBIdx j)]⟩
              (by simp [(hεB0_fam (capBIdx j)).le])
          have : ∀ (k' : Qv.Q.S.κ) (h : capBIdx j = k') (h' : (vNeg j).1 ∈ KB_fam (capBIdx j) ⟨j, rfl⟩),
              (vNeg j).1 ∈ KB_fam k' ⟨j, h⟩ := by intro k' h h'; subst h; exact h'
          exact this k hjk hs
        exact Set.disjoint_left.mp (hKB_pw_fam k (show (⟨i, rfl⟩ : {a : Idx // capBIdx a = k}) ≠ ⟨j, hjk⟩ from
          fun h => hji (congrArg Subtype.val h).symm)) hx hmem
    have hKA_disj_ZAi : Disjoint (KA i) Z_A_i := by
      refine Disjoint.union_right (hKA_Z_fam t ⟨i, rfl⟩) ?_
      rw [Set.disjoint_left]; rintro x hx ⟨j, hji, hjt, rfl | rfl⟩
      · have hmem : (uPos j).1 ∈ KA_fam t ⟨j, hjt⟩ := by
          have hs : (uPos j).1 ∈ KA_fam (topIdx j) ⟨j, rfl⟩ := by
            rw [← hΦA_1_fam (topIdx j) ⟨j, rfl⟩]
            exact hStrA_fam (topIdx j) ⟨j, rfl⟩ (WithLp.toLp 2 ![1, 0])
              ⟨by change -εA j ≤ 1; linarith [hεA0_fam (topIdx j)],
               by change (1 : ℝ) ≤ 1 + εA j; linarith [hεA0_fam (topIdx j)]⟩
              (by simp [(hεA0_fam (topIdx j)).le])
          have : ∀ (t' : Extra05TopCapIdx S2_r1) (h : topIdx j = t') (h' : (uPos j).1 ∈ KA_fam (topIdx j) ⟨j, rfl⟩),
              (uPos j).1 ∈ KA_fam t' ⟨j, h⟩ := by intro t' h h'; subst h; exact h'
          exact this t hjt hs
        exact Set.disjoint_left.mp (hKA_pw_fam t (show (⟨i, rfl⟩ : {a : Idx // topIdx a = t}) ≠ ⟨j, hjt⟩ from
          fun h => hji (congrArg Subtype.val h).symm)) hx hmem
      · have hmem : (uNeg j).1 ∈ KA_fam t ⟨j, hjt⟩ := by
          have hs : (uNeg j).1 ∈ KA_fam (topIdx j) ⟨j, rfl⟩ := by
            rw [← hΦA_0_fam (topIdx j) ⟨j, rfl⟩]
            exact hStrA_fam (topIdx j) ⟨j, rfl⟩ (WithLp.toLp 2 ![0, 0])
              ⟨by change -εA j ≤ 0; linarith [hεA0_fam (topIdx j)],
               by change (0 : ℝ) ≤ 1 + εA j; linarith [hεA0_fam (topIdx j)]⟩
              (by simp [(hεA0_fam (topIdx j)).le])
          have : ∀ (t' : Extra05TopCapIdx S2_r1) (h : topIdx j = t') (h' : (uNeg j).1 ∈ KA_fam (topIdx j) ⟨j, rfl⟩),
              (uNeg j).1 ∈ KA_fam t' ⟨j, h⟩ := by intro t' h h'; subst h; exact h'
          exact this t hjt hs
        exact Set.disjoint_left.mp (hKA_pw_fam t (show (⟨i, rfl⟩ : {a : Idx // topIdx a = t}) ≠ ⟨j, hjt⟩ from
          fun h => hji (congrArg Subtype.val h).symm)) hx hmem
    -- Filling disc `D_seg` from `S0.hTop0_pair`, reflected to match `(M_B k, topCap0 t)` order:
    obtain ⟨D_orig, hDorig_bdy, hDorig_disj, hDorig_small⟩ :=
      (S0.hTop0_pair k t).fill i.2.2.1
    obtain ⟨D_seg, hDseg_rng, hDseg_bdy⟩ := bdyV2_whitneySegLoop_swap D_orig hDorig_bdy
    -- Sign symmetry `M_B k` vs `topCap0 t`:
    have hsign_pos_BA :
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (W.M_B k).disc) (discCoreMap4D (S0.topCap0 t).disc)
          (vPos i).1 (uPos i).1 = 1 := by
      have hEq : discCoreMap4D (S0.topCap0 t).disc (uPos i).1 =
          discCoreMap4D (W.M_B k).disc (vPos i).1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHitPos i
      rw [bdyV2_sign_symm P.orient _ _ _ _ hEq]; exact hSignPos i
    have hsign_neg_BA :
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (W.M_B k).disc) (discCoreMap4D (S0.topCap0 t).disc)
          (vNeg i).1 (uNeg i).1 = -1 := by
      have hEq : discCoreMap4D (S0.topCap0 t).disc (uNeg i).1 =
          discCoreMap4D (W.M_B k).disc (vNeg i).1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHitNeg i
      rw [bdyV2_sign_symm P.orient _ _ _ _ hEq]; exact hSignNeg i
    -- Invoke `r2b_tight_given_strips_whitney`!
    obtain ⟨φ_F, φ_G, δ₀, ρ_c, Φ_col, W_r,
        hδ₀0, hδ₀_lt, hρc0, hρc_lt,
        hφF_cd, hφF_inv, hφG_cd, hφG_inv,
        hφF_neg, hφF_pos, hφG_neg, hφG_pos,
        hStripF, hStripG,
        hΦ_sm, hΦ_inj, hΦ_bij, hΦ_Ucol, hΦ_sheetF, hΦ_sheetG,
        hW_shell, hW_surf, hW_pts, hW_curve⟩ :=
      r2b_tight_given_strips_whitney P.orient P.continuous_r hη_1lip hKobs_cl
        (W.M_B k) (S0.topCap0 t) (W.validMB.hSmall k) (S0.hTop0_small t)
        (fun u hu => (bdyV2_MB_half_clear_obs Qv hLift S1 S2_r1 W k u hu).1)
        (fun u hu => (bdyV2_topCap0_half_clear_obs Qv hLift S1 S2_r1 W S0 t u hu).1)
        (S0.hTop0_hit_inner k t (uPos i) (vPos i) (hHitPos i)).2
        (S0.hTop0_hit_inner k t (uNeg i) (vNeg i) (hHitNeg i)).2
        (S0.hTop0_hit_inner k t (uPos i) (vPos i) (hHitPos i)).1
        (S0.hTop0_hit_inner k t (uNeg i) (vNeg i) (hHitNeg i)).1
        (hHitPos i).symm (hHitNeg i).symm hsign_pos_BA hsign_neg_BA
        (by
          intro x hx y hy hEq
          let vx : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1])⟩
          let vy : ClosedD2 := ⟨y, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hy.1])⟩
          rw [discCoreMap4D_eq_core (W.M_B k).disc vx, discCoreMap4D_eq_core (W.M_B k).disc vy] at hEq
          by_contra hne
          exact hx.2 (Or.inl (Or.inl ⟨vx, vy, rfl, fun h => hne (congrArg Subtype.val h), hEq⟩)))
        (by
          intro x hx y hy hEq
          let ux : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1])⟩
          let uy : ClosedD2 := ⟨y, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hy.1])⟩
          rw [discCoreMap4D_eq_core (S0.topCap0 t).disc ux, discCoreMap4D_eq_core (S0.topCap0 t).disc uy] at hEq
          by_contra hne
          exact hx.2 (Or.inl (Or.inl ⟨ux, uy, rfl, fun h => hne (congrArg Subtype.val h), hEq⟩)))
        (by
          intro x hx y hy hEq
          let vx : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1])⟩
          let uy : ClosedD2 := ⟨y, mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hy.1])⟩
          rw [discCoreMap4D_eq_core (W.M_B k).disc vx, discCoreMap4D_eq_core (S0.topCap0 t).disc uy] at hEq
          obtain ⟨j, hjt, hjk, huv⟩ := hCoverHits k t uy vx hEq.symm
          by_cases hji : j = i
          · subst hji
            rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Or.inl ⟨congrArg Subtype.val hv, congrArg Subtype.val hu⟩
            · exact Or.inr ⟨congrArg Subtype.val hv, congrArg Subtype.val hu⟩
          · exact False.elim (hx.2 (Or.inr ⟨j, hji, hjk, huv.imp (fun h => congrArg Subtype.val h.2)
              (fun h => congrArg Subtype.val h.2)⟩)))
        (ΦB_raw i) (ΦA_raw i) (hεB0_fam k) (hεA0_fam t)
        (hΦB_cd_fam k ⟨i, rfl⟩) (hΦB_inv_fam k ⟨i, rfl⟩)
        (hΦA_cd_fam t ⟨i, rfl⟩) (hΦA_inv_fam t ⟨i, rfl⟩)
        (hΦB_0_fam k ⟨i, rfl⟩) (hΦB_1_fam k ⟨i, rfl⟩)
        (hΦA_0_fam t ⟨i, rfl⟩) (hΦA_1_fam t ⟨i, rfl⟩)
        (fun w hw0 hw1 =>
          let hmem := hStrB_fam k ⟨i, rfl⟩ w hw0 hw1
          ⟨hKB_sub_fam k ⟨i, rfl⟩ hmem, Set.disjoint_left.mp hKB_disj_ZBi hmem⟩)
        (fun w hw0 hw1 =>
          let hmem := hStrA_fam t ⟨i, rfl⟩ w hw0 hw1
          ⟨hKA_sub_fam t ⟨i, rfl⟩ hmem, Set.disjoint_left.mp hKA_disj_ZAi hmem⟩)
        hUcol_open
        (Set.disjoint_left.mpr fun _ hy => hy.1.2)
        (fun _ hy => hy.1.1.2)
        (fun s hs => by
          have hmem : ΦB_raw i (WithLp.toLp 2 ![s, 0]) ∈ KB i :=
            hStrB_fam k ⟨i, rfl⟩ _ hs (by simp [(hεB0_fam k).le])
          obtain ⟨v, _, hv_half, hEq⟩ := hB_in_core i hmem
          have hclr := bdyV2_MB_half_clear_obs Qv hLift S1 S2_r1 W k v hv_half
          refine ⟨⟨⟨hVvor_sub i (Or.inl ⟨_, hmem, rfl⟩), ?_⟩, ?_⟩, ?_⟩
          · rw [hEq]; exact hB_in_shell v
          · rw [hEq]; exact hclr.1
          · rw [hEq]; exact hclr.2)
        (fun s hs => by
          have hmem : ΦA_raw i (WithLp.toLp 2 ![s, 0]) ∈ KA i :=
            hStrA_fam t ⟨i, rfl⟩ _ hs (by simp [(hεA0_fam t).le])
          obtain ⟨u, _, hu_half, hEq⟩ := hA_in_core i hmem
          have hclr := bdyV2_topCap0_half_clear_obs Qv hLift S1 S2_r1 W S0 t u hu_half
          refine ⟨⟨⟨hVvor_sub i (Or.inr ⟨_, hmem, rfl⟩), ?_⟩, ?_⟩, ?_⟩
          · rw [hEq]; exact hA_in_shell u
          · rw [hEq]; exact hclr.1
          · rw [hEq]; exact hclr.2)
        D_seg hDseg_bdy
        (by rw [hDseg_rng]; exact hDorig_disj)
        (by rw [hDseg_rng]; exact hDorig_small)
        (probe i).hsurf_sm (probe i).hP_fin (probe i).hKc_cpt (probe i).hcurve_sm
    let δ_s : ℝ := ρ_c / 8
    have hδs0 : 0 < δ_s := by dsimp only [δ_s]; linarith
    have hδs_lt : δ_s < ρ_c / 4 := by dsimp only [δ_s]; linarith
    have hδs_le_δ0 : δ_s ≤ δ₀ := by dsimp only [δ_s]; linarith
    refine ⟨φ_F, φ_G, δ_s, ρ_c, Φ_col, W_r,
      hδs0, hδs_lt, hρc0, by linarith,
      hφF_cd, hφF_inv, hφG_cd, hφG_inv,
      hφF_pos, hφF_neg, hφG_pos, hφG_neg,
      fun s t hs ht =>
        let h := hStripF s t (by linarith) (by linarith)
        ⟨h.1, fun hz => h.2 (Or.inl hz)⟩,
      fun t s hs ht =>
        let h := hStripG t s (by linarith) (by linarith)
        ⟨h.1, fun hz => h.2 (Or.inl hz)⟩,
      hΦ_sm, hΦ_inj, hΦ_bij,
      fun y hy => (hΦ_Ucol hy).1.1.1,
      Set.disjoint_left.mpr fun y hy => (hΦ_Ucol hy).1.2,
      Set.disjoint_left.mpr fun y hy => (hΦ_Ucol hy).2,
      fun y hy => (hΦ_Ucol hy).1.1.2,
      fun s t hs ht => hΦ_sheetF s t (by linarith) (by linarith),
      fun t s hs ht => hΦ_sheetG t s (by linarith) (by linarith),
      hW_shell, hW_surf, hW_pts, hW_curve⟩
  choose φ_F φ_G δ_s ρ_c Φ_col W_raw
    hδs0 hδs_lt hρc0 hρc1
    hφF_cd hφF_inv hφG_cd hφG_inv
    hφF_pos hφF_neg hφG_pos hφG_neg
    hStripF hStripG
    hΦ_sm hΦ_inj hΦ_bij hΦ_vor hΦ_v0 hΦ_s1 hΦ_sh hΦ_sheetF hΦ_sheetG
    hW_shell hW_surf hW_pts hW_curve using hEach
  exact ⟨{
    topIdx := topIdx
    capBIdx := capBIdx
    uPos := uPos
    uNeg := uNeg
    vPos := vPos
    vNeg := vNeg
    hHitPos := hHitPos
    hHitNeg := hHitNeg
    hOppSign := hOppSign
    hCoverHits := hCoverHits
    hCapB_fib_fin := hCapB_fib_fin
    hTop_fib_fin := hTop_fib_fin
    ρ_c := ρ_c
    hρc0 := hρc0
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
    δ_strip := δ_s
    hδs0 := hδs0
    hδs_lt := hδs_lt
    hφF_pts := fun i => ⟨hφF_pos i, hφF_neg i⟩
    hφG_pts := fun i => ⟨hφG_pos i, hφG_neg i⟩
    hφF_ball := fun i => by
      rintro _ ⟨p, ⟨h0, h1⟩, rfl⟩
      have hp : p = WithLp.toLp 2 ![p 0, p 1] := by ext a; fin_cases a <;> rfl
      rw [hp]; exact (hStripF i (p 0) (p 1) h0 h1).1
    hφG_ball := fun i => by
      rintro _ ⟨p, ⟨h0, h1⟩, rfl⟩
      have hp : p = WithLp.toLp 2 ![p 0, p 1] := by ext a; fin_cases a <;> rfl
      rw [hp]; exact (hStripG i (p 0) (p 1) h1 h0).1
    hΦ_sheetF := hΦ_sheetF
    hΦ_sheetG := hΦ_sheetG
    hF_strip_clean := fun i k v s t hs ht hEq => by
      rw [hΦ_sheetF i s t hs ht] at hEq
      have hst := hStripF i s t hs ht
      let w : ClosedD2 := ⟨φ_F i (WithLp.toLp 2 ![s, t]),
        mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hst.1])⟩
      rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc w] at hEq
      have hk : k = capBIdx i := by
        by_contra hne
        exact hst.2 (Or.inr ⟨k, hne, w, v, rfl, hEq.symm⟩)
      subst hk
      have hvw : v = w := by
        by_contra hne
        exact hst.2 (Or.inl ⟨w, v, rfl, Ne.symm hne, hEq.symm⟩)
      exact ⟨rfl, congrArg Subtype.val hvw⟩
    hG_strip_clean := fun i u t s hs ht hEq => by
      rw [hΦ_sheetG i t s hs ht] at hEq
      have hst := hStripG i t s hs ht
      let w : ClosedD2 := ⟨φ_G i (WithLp.toLp 2 ![t, s]),
        mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hst.1])⟩
      rw [discCoreMap4D_eq_core (S0.topCap0 (topIdx i)).disc w] at hEq
      have huw : u = w := by
        by_contra hne
        exact hst.2 (Or.inl ⟨w, u, rfl, Ne.symm hne, hEq.symm⟩)
      exact congrArg Subtype.val huw
    hCol_bdry_pw := fun i j hij => (hVvor_pw hij).mono (hΦ_vor i) (hΦ_vor j)
    hCol_disj_v0Obs := hΦ_v0
    hCol_disj_stage1Obs := hΦ_s1
    hCol_shell := hΦ_sh
    W_raw := W_raw
    hWraw_shell := hW_shell
    hWraw_surf := hW_surf
    hWraw_pts := hW_pts
    hWraw_curve := hW_curve
  }⟩

end StageABConstruction

#print axioms bdyV2_sign_symm
#print axioms bdyV2_whitneySegLoop_swap
#print axioms bdyV2_MB_half_clear_obs
#print axioms bdyV2_topCap0_half_clear_obs
#print axioms bdyV2_exists_global_strips_and_raw_whitney

end Poincare4DModern.Core
