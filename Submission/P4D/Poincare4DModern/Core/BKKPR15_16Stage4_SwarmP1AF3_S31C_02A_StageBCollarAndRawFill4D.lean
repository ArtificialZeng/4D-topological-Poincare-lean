import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B2_TopCapFamilyClean4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step B — Pairwise-Disjoint Clean Collars, Strip Homeos & Raw `(1/10)`-Shell Fills
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_02A_StageBCollarAndRawFill4D`)

Bridges compiled Stage 0 (`Sub32V2_01B2.Sub32Stage0CleanCaps`) directly to Step C (`S32C_04`) and
Step D (`03D1B` / `03D2B1` / `03D2B2A`), producing a complete, obstruction-free **Step B** bundle
`S31CStageBRawCollars`:

1. **`s31cParabLensToClosedD2`** & **`s31c_bdry_fill_to_lens`**:
   Explicit continuous inverse `parabLens2D → ClosedD2` of `close3LensFillParam`, converting any
   boundary-aligned disc `D_bdry : C(ClosedD2, M)` directly into a continuous map `f_raw : Euc 2 → M`
   on `parabLens2D` agreeing verbatim with `Φ_col` on `parabLensBdry2D`.
2. **`s31c_exists_pairwise_disjoint_open_nbhd`**:
   Voronoi separation lemma producing pairwise-disjoint open neighborhoods `U i ⊇ C i` for any
   locally finite pairwise-disjoint family of nonempty closed sets `C : α → Set M` in a metric space.
3. **`s31c_stageB_collar_and_raw_fill`** & **`s31c_stage0_and_stageB_of_witness`**:
   Given `W : V0Round1WitnessV2` and `C0 : Sub32Stage0CleanCaps`, builds:
   - Countable pairing index `Idx` covering ALL intersections of `C0.topCap0` and `W.M_B` with exact
     opposite transverse signs (`+1` at `(vPos, uPos)`, `-1` at `(vNeg, uNeg)`),
   - Globally routed pairwise-disjoint smooth strip homeos `φ_F, φ_G : Idx → (Euc 2 ≃ₜ Euc 2)` on
     `ball 0 (1/2)` avoiding ALL self-double-points AND cross-intersections (`hF_strip_clean`,
     `hG_strip_clean_global`, `hF_arc_off_T`, `hG_arc_off_B` — matching `03D2B2A` verbatim!),
   - Pairwise-disjoint smooth 4D collar charts `(ρ_c i, Φ_col i)` (`hCol_bdry_pw`) strictly inside
     the `(1/10) * R_W` shell and avoiding BOTH `v0Stage4Obs Qv` (including `b_A ∪ b_B`) AND
     `s32cStage1Obstacle Qv hLift S1 S2_r1`,
   - Locally finite `(9/20) * R_W` open shell family (`hShell920_lf`, immediately delivering `hCol_lf`
     for Step D!),
   - Raw continuous filled Whitney discs `f_raw i : Euc 2 → M` on `parabLens2D` matching `Φ_col i` on
     `parabLensBdry2D`, avoiding `v0Stage4Obs Qv` (including `b_A ∪ b_B`), inside the `(1/10) * R_W`
     shell around `p₀ i := (W.M_B (capBIdx i)).disc.core (vPos i)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff InnerProductSpace unitInterval

/-! ## Section 1: Continuous `parabLens2D → ClosedD2` Map & Voronoi Neighborhood Separation -/

section GeometricPrimitives

open scoped Classical in
/-- Explicit continuous inverse `parabLens2D → ClosedD2` of `close3LensFillParam`,
clamped to `(0, 0)` outside `parabLens2D`. -/
def s31cParabLensToClosedD2 (p : Euc 2) : ClosedD2 :=
  if hp : p ∈ parabLens2D then
    let y : ℝ := if |p 0| < 1 then p 1 / Real.sqrt (1 - p 0 ^ 2) else 0
    ⟨WithLp.toLp 2 ![p 0, y], by
      rw [mem_closedBall_zero_iff]
      have hsq_le : p 0 ^ 2 + y ^ 2 ≤ 1 := by
        dsimp only [y]
        split_ifs with hlt
        · have h1m : 0 < 1 - p 0 ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hlt]
          have hp1_abs : |p 1| ≤ 1 - p 0 ^ 2 := abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩
          have hp1_sq : p 1 ^ 2 ≤ (1 - p 0 ^ 2) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (p 1), hp1_abs]
          rw [div_pow, Real.sq_sqrt h1m.le]
          have hdiv : p 1 ^ 2 / (1 - p 0 ^ 2) ≤ 1 - p 0 ^ 2 :=
            (div_le_iff₀ h1m).mpr (by nlinarith)
          linarith
        · have heq1 : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
          have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
          nlinarith
      have hnorm_sq : ‖(WithLp.toLp 2 ![p 0, y] : Euc 2)‖ ^ 2 = p 0 ^ 2 + y ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![p 0, y] : Euc 2)]⟩
  else
    ⟨0, mem_closedBall_self zero_le_one⟩

lemma s31cParabLensToClosedD2_continuousOn :
    ContinuousOn s31cParabLensToClosedD2 parabLens2D := by
  let yFun : Euc 2 → ℝ := fun p => if |p 0| < 1 then p 1 / Real.sqrt (1 - p 0 ^ 2) else 0
  have hyFun_cont : ContinuousOn yFun parabLens2D := by
    intro p hp
    by_cases hlt : |p 0| < 1
    · have h1m : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hlt]
      have hopen : IsOpen {q : Euc 2 | |q 0| < 1} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const
      have hcont_div : ContinuousAt (fun q : Euc 2 => q 1 / Real.sqrt (1 - q 0 ^ 2)) p :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt).div
          ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)).sqrt.continuousAt)
          (Real.sqrt_pos.mpr h1m).ne'
      have hev : yFun =ᶠ[𝓝 p] fun q : Euc 2 => q 1 / Real.sqrt (1 - q 0 ^ 2) :=
        Filter.eventually_of_mem (hopen.mem_nhds hlt) fun q hq => by
          have hq' : |q 0| < 1 := hq
          simp [yFun, hq']
      exact (hcont_div.congr hev.symm).continuousWithinAt
    · have heq1 : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
      have hp0_sq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
      have hy_p : yFun p = 0 := by simp [yFun, hlt]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε0
      have hsqrt_cont : ContinuousAt (fun q : Euc 2 => Real.sqrt (1 - q 0 ^ 2)) p :=
        ((continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)).sqrt).continuousAt
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hsqrt_cont ε hε0
      refine ⟨δ, hδ0, fun q hq hqδ => ?_⟩
      rw [hy_p, Real.dist_eq, sub_zero]
      have hbound : |yFun q| ≤ Real.sqrt (1 - q 0 ^ 2) := by
        dsimp only [yFun]
        split_ifs with hqlt
        · have h1m : 0 < 1 - q 0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hqlt]
          have hq1_abs : |q 1| ≤ 1 - q 0 ^ 2 := abs_le.mpr ⟨by linarith [hq.2.1], hq.2.2⟩
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr h1m), div_le_iff₀ (Real.sqrt_pos.mpr h1m),
            Real.mul_self_sqrt h1m.le]
          exact hq1_abs
        · rw [abs_zero]; exact Real.sqrt_nonneg _
      have hsq_lt : Real.sqrt (1 - q 0 ^ 2) < ε := by
        have h1 := hδ hqδ
        rw [hp0_sq, sub_self, Real.sqrt_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg (Real.sqrt_nonneg _)] at h1
        exact h1
      exact lt_of_le_of_lt hbound hsq_lt
  have hval_cont : ContinuousOn (fun p : Euc 2 => (WithLp.toLp 2 ![p 0, yFun p] : Euc 2)) parabLens2D :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
        · exact hyFun_cont)
  rw [continuousOn_iff_continuous_domRestrict] at hval_cont ⊢
  refine Continuous.subtype_mk ?_ _
  exact hval_cont.congr fun p => by
    change (WithLp.toLp 2 ![p.1 0, yFun p.1] : Euc 2) = (s31cParabLensToClosedD2 p.1).1
    dsimp only [s31cParabLensToClosedD2, yFun]
    simp only [p.2, ↓reduceDIte]

lemma s31cParabLensToClosedD2_bdry {p : Euc 2} (hp : p ∈ parabLensBdry2D) :
    ∃ z : BoundaryS1, s31cParabLensToClosedD2 p = boundaryS1ToD2 z ∧
      close3ParabLensBdryParam z = p := by
  have hp_lens : p ∈ parabLens2D := by
    have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hp.1]
    refine ⟨hp.1, ?_, ?_⟩ <;> (rcases hp.2 with h | h <;> linarith)
  have hnorm1 : ‖(s31cParabLensToClosedD2 p : Euc 2)‖ = 1 := by
    dsimp only [s31cParabLensToClosedD2]
    simp only [hp_lens, ↓reduceDIte]
    have hsq : p 0 ^ 2 + (if |p 0| < 1 then p 1 / Real.sqrt (1 - p 0 ^ 2) else 0) ^ 2 = 1 := by
      split_ifs with hlt
      · have h1m : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hlt]
        have hp1_sq : p 1 ^ 2 = (1 - p 0 ^ 2) ^ 2 := by
          rcases hp.2 with h | h
          · rw [h]; ring
          · rw [h]
        rw [div_pow, Real.sq_sqrt h1m.le, hp1_sq]
        field_simp [h1m.ne']; ring
      · have heq1 : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
        have hsq0 : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
        linarith
    have hn_sq : ‖(WithLp.toLp 2 ![p 0, if |p 0| < 1 then p 1 / Real.sqrt (1 - p 0 ^ 2) else 0] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 ![p 0, if |p 0| < 1 then p 1 / Real.sqrt (1 - p 0 ^ 2) else 0] : Euc 2)]
  let z : BoundaryS1 := ⟨(s31cParabLensToClosedD2 p).1, mem_sphere_zero_iff_norm.mpr hnorm1⟩
  refine ⟨z, Subtype.ext rfl, ?_⟩
  ext i; fin_cases i
  · change (s31cParabLensToClosedD2 p).1 0 = p 0
    simp [s31cParabLensToClosedD2, hp_lens]
  · change (if 0 ≤ (s31cParabLensToClosedD2 p).1 1 then 1 - ((s31cParabLensToClosedD2 p).1 0) ^ 2
        else ((s31cParabLensToClosedD2 p).1 0) ^ 2 - 1) = p 1
    have h0eq : (s31cParabLensToClosedD2 p).1 0 = p 0 := by simp [s31cParabLensToClosedD2, hp_lens]
    have h1eq : (s31cParabLensToClosedD2 p).1 1 =
        if |p 0| < 1 then p 1 / Real.sqrt (1 - p 0 ^ 2) else 0 := by
      simp [s31cParabLensToClosedD2, hp_lens]
    rw [h0eq, h1eq]
    by_cases hlt : |p 0| < 1
    · have h1m : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0), hlt]
      rw [ite_eq_left hlt]
      rcases hp.2 with hlo | hhi
      · have hneg : p 1 / Real.sqrt (1 - p 0 ^ 2) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr h1m)
        rw [ite_eq_right (not_le.mpr hneg), hlo]
      · have hpos : 0 ≤ p 1 / Real.sqrt (1 - p 0 ^ 2) :=
          div_nonneg (by linarith) (Real.sqrt_nonneg _)
        rw [ite_eq_left hpos, hhi]
    · have heq1 : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
      have hsq0 : p 0 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
      rw [ite_eq_right hlt, ite_eq_left le_rfl]
      rcases hp.2 with hlo | hhi <;> linarith

/-- Convert any continuous `D_bdry : C(ClosedD2, M)` agreeing with `Φ_col ∘ close3ParabLensBdryParam`
on `BoundaryS1` into a continuous map `f : Euc 2 → M` on `parabLens2D` agreeing verbatim with `Φ_col`
on `parabLensBdry2D`, with `f '' parabLens2D ⊆ Set.range D_bdry`. -/
theorem s31c_bdry_fill_to_lens
    {M : Type*} [TopologicalSpace M] {Φ_col : Euc4 → M}
    (D_bdry : C(ClosedD2, M))
    (hD_bdy : ∀ z : BoundaryS1, D_bdry (boundaryS1ToD2 z) =
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0])) :
    ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      f '' parabLens2D ⊆ Set.range D_bdry := by
  refine ⟨fun p => D_bdry (s31cParabLensToClosedD2 p),
    D_bdry.continuous.comp_continuousOn s31cParabLensToClosedD2_continuousOn, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz_eq, hz_p⟩ := s31cParabLensToClosedD2_bdry hp
    dsimp only
    rw [hz_eq, hD_bdy z, hz_p]
  · rintro _ ⟨p, _, rfl⟩; exact ⟨s31cParabLensToClosedD2 p, rfl⟩

/-- **Voronoi Open Separation for Locally Finite Pairwise-Disjoint Closed Sets**:
Given any locally finite pairwise-disjoint family `C : α → Set M` of nonempty closed sets in a
metric space `M`, produces pairwise-disjoint open neighborhoods `U i ⊇ C i`. -/
theorem s31c_exists_pairwise_disjoint_open_nbhd
    {M : Type*} [MetricSpace M] {α : Type*}
    {C : α → Set M}
    (hC_cl : ∀ i, IsClosed (C i))
    (hC_ne : ∀ i, (C i).Nonempty)
    (hC_lf : LocallyFinite C)
    (hC_pw : Pairwise fun i j => Disjoint (C i) (C j)) :
    ∃ U : α → Set M,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, C i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  classical
  let other (i : α) : Set M := ⋃ j : {j : α // j ≠ i}, C j.1
  have hother_cl : ∀ i, IsClosed (other i) := fun i =>
    (hC_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hC_cl j.1
  let U (i : α) : Set M :=
    if (other i).Nonempty then {x : M | Metric.infDist x (C i) < Metric.infDist x (other i)}
    else Set.univ
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    dsimp only [U]
    split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt (C i)) (Metric.continuous_infDist_pt (other i))
    · exact isOpen_univ
  · intro i x hx
    dsimp only [U]
    split_ifs with hne
    · change Metric.infDist x (C i) < Metric.infDist x (other i)
      rw [Metric.infDist_zero_of_mem hx]
      have hx_not : x ∉ other i := fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hC_pw j.2.symm) hx hj
      obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp (hother_cl i).isOpen_compl x hx_not
      refine lt_of_lt_of_le hε0 ((Metric.le_infDist hne).mpr fun y hy => ?_)
      by_contra hlt; push Not at hlt
      exact hball (Metric.mem_ball'.mpr hlt) hy
    · trivial
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hne_i : (other i).Nonempty := by
      rcases hC_ne j with ⟨y, hy⟩
      exact ⟨y, Set.mem_iUnion.mpr ⟨⟨j, hij.symm⟩, hy⟩⟩
    have hne_j : (other j).Nonempty := by
      rcases hC_ne i with ⟨y, hy⟩
      exact ⟨y, Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hy⟩⟩
    dsimp only [U] at hxi hxj
    rw [ite_eq_left hne_i] at hxi
    rw [ite_eq_left hne_j] at hxj
    have h1 : Metric.infDist x (other i) ≤ Metric.infDist x (C j) :=
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion (fun k : {k : α // k ≠ i} => C k.1) ⟨j, hij.symm⟩) (hC_ne j)
    have h2 : Metric.infDist x (other j) ≤ Metric.infDist x (C i) :=
      Metric.infDist_le_infDist_of_subset (Set.subset_iUnion (fun k : {k : α // k ≠ j} => C k.1) ⟨i, hij⟩) (hC_ne i)
    have hlt1 : Metric.infDist x (C i) < Metric.infDist x (C j) := lt_of_lt_of_le hxi h1
    have hlt2 : Metric.infDist x (C j) < Metric.infDist x (C i) := lt_of_lt_of_le hxj h2
    linarith

end GeometricPrimitives

/-! ## Section 2: Step B Output Bundle (`S31CStageBRawCollars`) -/

section StageBStructure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Generic free-radius Step B output bundle from `C0 : Sub32Stage0CleanCaps`
(`M_B0 := W.M_B`, `topCap0 := C0.topCap0`): supplies pairwise-disjoint clean 4D collars
`(ρ_c, Φ_col)`, global clean strip homeos `(φ_F, φ_G)`, locally finite `(9/20) * η_r2W` shells,
and raw continuous `(1/10) * η_r2W`-shell filled discs avoiding `v0Stage4Obs Qv` (including
`b_A ∪ b_B`), aligned with `S32C_04` and `03D2B2A` verbatim! -/
structure S31CStageBRawCollarsGen
    {η η_branch : ControlRadius} (η_r1 η_body η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (C0 : Sub32Stage0CleanCaps η_r1 η_body Qv hLift S1 S2_r1 W) : Type 1 where
  Idx : Type
  hIdx_countable : Countable Idx
  topIdx : Idx → Extra05TopCapIdx S2_r1
  capBIdx : Idx → Qv.Q.S.κ
  uPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vPos : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hHitPos : ∀ i, (C0.topCap0 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i, (C0.topCap0 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i)
  hPos_half : ∀ i, ‖(uPos i : Euc 2)‖ < 1 / 2 ∧ ‖(vPos i : Euc 2)‖ < 1 / 2
  hNeg_half : ∀ i, ‖(uNeg i : Euc 2)‖ < 1 / 2 ∧ ‖(vNeg i : Euc 2)‖ < 1 / 2
  hSignPos : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (W.M_B (capBIdx i)).disc)
      (discCoreMap4D (C0.topCap0 (topIdx i)).disc) (vPos i).1 (uPos i).1 = 1
  hSignNeg : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (W.M_B (capBIdx i)).disc)
      (discCoreMap4D (C0.topCap0 (topIdx i)).disc) (vNeg i).1 (uNeg i).1 = -1
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (C0.topCap0 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (C0.topCap0 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (C0.topCap0 t).disc.core u = (W.M_B k).disc.core v →
      ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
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
      discCoreMap4D (C0.topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (W.M_B k).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean_global : ∀ i t (u : ClosedD2), ∀ t' s : ℝ, |s| ≤ 1 + δ_strip i → |t'| ≤ δ_strip i →
    (C0.topCap0 t).disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t', s])) →
      t = topIdx i ∧ u.1 = φ_G i (WithLp.toLp 2 ![t', s])
  hG_arc_off_B : ∀ i k (v : ClosedD2), ∀ s : ℝ, |s| < 1 →
    (W.M_B k).disc.core v ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))
  hF_arc_off_T : ∀ i t (u : ClosedD2), ∀ s : ℝ, |s| < 1 →
    (C0.topCap0 t).disc.core u ≠ Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hCol_bdry_pw : Pairwise fun i j : Idx =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D)
  hCol_disj_v0Obs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D) (v0Stage4Obs Qv)
  hCol_disj_stage1Obs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (s32cStage1Obstacle Qv hLift S1 S2_r1)
  hCol_disj_fullObs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (s32cFullObstacle Qv hLift S1 S2_r1)
  hCol_shell : ∀ i, ∀ y ∈ Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D,
    dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
      (1 / 10 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))
  hShell920_lf : LocallyFinite fun i : Idx =>
    {y : M | dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r y) <
      (9 / 20 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))}
  f_raw : Idx → Euc 2 → M
  hf_raw_cont : ∀ i, ContinuousOn (f_raw i) parabLens2D
  hf_raw_bdry : ∀ i, ∀ p ∈ parabLensBdry2D,
    f_raw i p = Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  hf_raw_disj_v0Obs : ∀ i, Disjoint (f_raw i '' parabLens2D) (v0Stage4Obs Qv)
  hf_raw_shell : ∀ i, ∀ p ∈ parabLens2D,
    dist (r ((W.M_B (capBIdx i)).disc.core (vPos i))) (r (f_raw i p)) <
      (1 / 10 : ℝ) * η_r2W (r ((W.M_B (capBIdx i)).disc.core (vPos i)))

/-- Canonical-radius alias for `S31CStageBRawCollarsGen`. -/
abbrev S31CStageBRawCollars
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (C0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W) : Type 1 :=
  S31CStageBRawCollarsGen (extra05_r1CapRadius η_fill)
    (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
    (extra05_r2WhitRadius η_fill) Qv hLift S1 S2_r1 W C0

end StageBStructure

/-! ## Section 3: Affine Strip, Inner-Cap Obstacle Clearance & Single-Pair Collar Helpers -/

section StageBHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private def s31cStripAff (swap : Bool) (flip : Bool) (p : Euc 2) : Euc 2 :=
  if swap then
    WithLp.toLp 2 ![(p 1 + 1) / 2, if flip then -p 0 else p 0]
  else
    WithLp.toLp 2 ![(p 0 + 1) / 2, if flip then -p 1 else p 1]

private def s31cStripAffInv (swap : Bool) (flip : Bool) (q : Euc 2) : Euc 2 :=
  if swap then
    WithLp.toLp 2 ![if flip then -q 1 else q 1, 2 * q 0 - 1]
  else
    WithLp.toLp 2 ![2 * q 0 - 1, if flip then -q 1 else q 1]

private lemma s31cStripAff_contDiff (swap flip : Bool) : ContDiff ℝ ∞ (s31cStripAff swap flip) := by
  unfold s31cStripAff
  cases swap <;> cases flip <;>
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_) <;>
    fin_cases i
  all_goals
    first
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const).div_const 2
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const).div_const 2
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma s31cStripAffInv_contDiff (swap flip : Bool) : ContDiff ℝ ∞ (s31cStripAffInv swap flip) := by
  unfold s31cStripAffInv
  cases swap <;> cases flip <;>
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_) <;>
    fin_cases i
  all_goals
    first
    | exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub contDiff_const
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private def s31cStripAffHomeo (swap flip : Bool) : Euc 2 ≃ₜ Euc 2 where
  toFun := s31cStripAff swap flip
  invFun := s31cStripAffInv swap flip
  left_inv := fun p => by
    cases swap <;> cases flip <;> ext i <;> fin_cases i <;> simp [s31cStripAff, s31cStripAffInv] <;> ring
  right_inv := fun q => by
    cases swap <;> cases flip <;> ext i <;> fin_cases i <;> simp [s31cStripAff, s31cStripAffInv]
  continuous_toFun := (s31cStripAff_contDiff swap flip).continuous
  continuous_invFun := (s31cStripAffInv_contDiff swap flip).continuous

omit [SecondCountableTopology M] in
private lemma s31c_chart_diff_2d {f : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f) (x : Euc 2) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x :=
  (contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp x
        hf.contMDiffAt).differentiableAt (by simp)

private lemma s31c_homeo_bij_fderiv (φ : Euc 2 ≃ₜ Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφinv : ContDiff ℝ ∞ φ.symm) (p : Euc 2) :
    Function.Bijective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := by
  have hc := fderiv_comp p (hφinv.differentiable (by simp) (φ p)) (hφ.differentiable (by simp) p)
  have hcomp : (φ.symm : Euc 2 → Euc 2) ∘ (φ : Euc 2 → Euc 2) = id := funext φ.symm_apply_apply
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := fun v₁ v₂ h => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hc
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, h]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma s31c_r1Cap_eq_r2Whit_div12 (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t = extra05_r2WhitRadius η_fill t / 12 := by
  unfold extra05_r1CapRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (s32c_r2Whit_one_lipschitz η_fill)]
  norm_num

/-- Every inner point `‖v‖ < 1/2` of `W.M_B k` avoids BOTH `v0Stage4Obs Qv` AND
`s32cStage1Obstacle Qv hLift S1 S2_r1`! -/
lemma s31c_MB_inner_clear_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (k : Qv.Q.S.κ) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ < 1 / 2) :
    (W.M_B k).disc.core v ∉ v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  have hNotV0 : (W.M_B k).disc.core v ∉ v0Stage4Obs Qv := by
    rintro (((hW | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp (W.M_B k).disc.disjoint_K ((W.M_B k).disc.range_core_subset ⟨v, rfl⟩) hW
    · rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
      exact Set.disjoint_left.mp (W.validMB.hOuterCollarCore k l) ⟨v, rfl⟩ (Set.image_subset_range _ _ hl)
    · rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
      exact Set.disjoint_left.mp (W.hMB_inner_clear_capBdy k m) ⟨v, hv, rfl⟩ hm
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (W.validMB.hInner_clear_neckSlab k m) ⟨v, hv, rfl⟩ hm
  have hInExact : (W.M_B k).disc.core v ∈ SwarmV5.swarmRound2ExactDualCore Qv k (W.M_B k) :=
    Or.inr ⟨v, rfl⟩
  rintro (h0 | ((h0' | hT) | hS2))
  · exact hNotV0 h0
  · exact hNotV0 (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv h0')
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    rw [S1.stage1_thickening_eq l] at hl
    rcases hl with hRet | hTor
    · exact Set.disjoint_left.mp (W.hRetBase_clear_MB k l) hRet ⟨v, rfl⟩
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hTor_clear_exact k l j) hj hInExact
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hA | hB⟩
    · rcases Set.mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j).1 hj hInExact
    · rcases Set.mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (W.hS2Body_clear_exact k l j).2 hj hInExact

/-- Every inner point `‖u‖ < 1/2` of `C0.topCap0 t` avoids BOTH `v0Stage4Obs Qv` AND
`s32cStage1Obstacle Qv hLift S1 S2_r1`! -/
lemma s31c_topCap0_inner_clear_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    {W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1}
    (C0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W)
    (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
    (C0.topCap0 t).disc.core u ∉ v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1 := by
  have hNotV0 : (C0.topCap0 t).disc.core u ∉ v0Stage4Obs Qv := C0.hTop0_half_clear_v0Obs t u hu
  have hInOpen : (C0.topCap0 t).disc.core u ∈ swarmTwoRoundOpenCap (C0.topCap0 t) :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
  rcases t with ⟨k, j, b1, b2, i⟩
  rintro (h0 | ((h0' | hT) | hS2))
  · exact hNotV0 h0
  · exact hNotV0 (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv h0')
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    by_cases hlk : l = k
    · subst hlk
      exact Set.disjoint_left.mp (C0.hTop0_ownBranch l j b1 b2 i) hInOpen (Or.inl hl)
    · exact Set.disjoint_left.mp (C0.hTop0_foreignBody ⟨k, j, b1, b2, i⟩ l hlk)
        ⟨u, rfl⟩ (Or.inl (Or.inl hl))
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hA | hB⟩
    · rcases Set.mem_iUnion.mp hA with ⟨j', hj'⟩
      by_cases hlk : l = k
      · subst hlk
        cases b1
        · by_cases hjj' : j' = j
          · subst hjj'
            exact Set.disjoint_left.mp (C0.hTop0_ownBranch l j' false b2 i) hInOpen (Or.inr hj')
          · exact Set.disjoint_left.mp (C0.hTop0_otherOwn l j false b2 i) ⟨u, rfl⟩
              (Or.inl (Set.mem_iUnion.mpr ⟨⟨j', hjj'⟩, hj'⟩))
        · exact Set.disjoint_left.mp (C0.hTop0_otherOwn l j true b2 i) ⟨u, rfl⟩
            (Or.inl (Set.mem_iUnion.mpr ⟨j', hj'⟩))
      · exact Set.disjoint_left.mp (C0.hTop0_foreignBody ⟨k, j, b1, b2, i⟩ l hlk)
          ⟨u, rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩)))
    · rcases Set.mem_iUnion.mp hB with ⟨j', hj'⟩
      by_cases hlk : l = k
      · subst hlk
        cases b1
        · exact Set.disjoint_left.mp (C0.hTop0_otherOwn l j false b2 i) ⟨u, rfl⟩
            (Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩))
        · by_cases hjj' : j' = j
          · subst hjj'
            exact Set.disjoint_left.mp (C0.hTop0_ownBranch l j' true b2 i) hInOpen (Or.inr hj')
          · exact Set.disjoint_left.mp (C0.hTop0_otherOwn l j true b2 i) ⟨u, rfl⟩
              (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hjj'⟩, hj'⟩))
      · exact Set.disjoint_left.mp (C0.hTop0_foreignBody ⟨k, j, b1, b2, i⟩ l hlk)
          ⟨u, rfl⟩ (Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩))

/-- Local finiteness of the `(9/20) * R_W` open shells anchored at `p₀ i ∈ Set.range (W.M_B (capBIdx i)).disc.framing`
whenever `capBIdx` has finite fibers! -/
lemma s31c_shell920_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hMB_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (W.M_B k).disc.framing)
    {Idx : Type*} (capBIdx : Idx → Qv.Q.S.κ) (p₀ : Idx → M)
    (hp₀_mem : ∀ i, p₀ i ∈ Set.range (W.M_B (capBIdx i)).disc.framing)
    (hFib_fin : ∀ k, {i : Idx | capBIdx i = k}.Finite) :
    LocallyFinite fun i : Idx =>
      {y : M | dist (r (p₀ i)) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))} := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  let η_W := extra05_r2WhitRadius η_fill
  have hlip : ∀ x y : HalfLine, |η_W x - η_W y| ≤ (1 / 12 : ℝ) * dist x y :=
    s32c_r2Whit_lipschitz η_fill
  have hBall_cpt : ∀ (t : HalfLine) (R : ℝ), IsCompact (Metric.closedBall t R) := fun t R => by
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall t R =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall (t : ℝ) R := by
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
      · rintro ⟨hz0, hzB⟩; exact ⟨⟨z, hz0⟩, hzB, rfl⟩
    exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      (hsub ▸ (isCompact_closedBall (t : ℝ) R).inter_left isClosed_Ici)
  intro x
  let U : Set M := r ⁻¹' Metric.ball (r x) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage P.continuous_r
  have hxU : x ∈ U := by simp [U]
  obtain ⟨M₀, hM₀⟩ :=
    ((hBall_cpt (r x) 1).image η_W.continuous_toFun).isBounded.subset_closedBall (0 : ℝ)
  let M₁ : ℝ := max M₀ 1
  have hη_le : ∀ t ∈ Metric.closedBall (r x) 1, η_W t ≤ M₁ := fun t ht => by
    have hm := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (η_W.pos t).le] at hm
    exact hm.trans (le_max_left _ _)
  let B₁ : ℝ := M₁
  let B₃ : ℝ := 1 + B₁
  let K_big : Set M := r ⁻¹' Metric.closedBall (r x) B₃
  have hKbig_cpt : IsCompact K_big := hr_proper.isCompact_preimage (hBall_cpt (r x) B₃)
  have hSk_fin : {k : Qv.Q.S.κ | (Set.range (W.M_B k).disc.framing ∩ K_big).Nonempty}.Finite :=
    hMB_lf.finite_nonempty_inter_compact hKbig_cpt
  refine ⟨U, hU_open.mem_nhds hxU, (hSk_fin.biUnion fun k _ => hFib_fin k).subset ?_⟩
  rintro i ⟨y, hyS, hyU⟩
  have hry_ball : r y ∈ Metric.closedBall (r x) 1 := Metric.ball_subset_closedBall hyU
  have hηy : η_W (r y) ≤ M₁ := hη_le (r y) hry_ball
  have hlip_i := (abs_le.mp (hlip (r (p₀ i)) (r y))).2
  have hdy : dist (r (p₀ i)) (r y) < (9 / 20 : ℝ) * η_W (r (p₀ i)) := hyS
  have hdist_le : dist (r (p₀ i)) (r y) ≤ B₁ := by
    have h1 : η_W (r (p₀ i)) ≤ η_W (r y) + (1 / 12 : ℝ) * dist (r (p₀ i)) (r y) := by linarith
    have h2 : dist (r (p₀ i)) (r y) ≤ (9 / 20 : ℝ) * M₁ + (9 / 240 : ℝ) * dist (r (p₀ i)) (r y) := by
      nlinarith [hηy, hdy, h1]
    have hM1_pos : (0 : ℝ) < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    dsimp only [B₁]; nlinarith
  refine Set.mem_iUnion₂.mpr ⟨capBIdx i, ⟨p₀ i, hp₀_mem i, ?_⟩, rfl⟩
  change dist (r (p₀ i)) (r x) ≤ B₃
  have htri := dist_triangle (r (p₀ i)) (r y) (r x)
  have hyx : dist (r y) (r x) ≤ 1 := Metric.mem_closedBall.mp hry_ball
  dsimp only [B₃]; linarith

set_option maxHeartbeats 800000 in
/-- **Single-Pair Collar & Raw `(1/10)`-Shell Fill Builder**:
Given pre-routed smooth strip homeomorphisms `ΦB_raw, ΦA_raw : Euc 2 ≃ₜ Euc 2` with strip sets
`KB_set, KA_set ⊆ ball 0 (1/2)` on `B₀` and `A₀`, normalizes the transverse orientation sign,
constructs `(ρ_c, Φ_col)` inside `U_amb_col` via `exists_whitney_circle_collar_chart_4d`, builds
the convex boundary homotopy `H_hom` to `D_seg` (from `SwarmFilledPairing`, already matching
orientation with zero reflection!), and converts `D_bdry` into `f_raw : Euc 2 → M` on `parabLens2D`. -/
private theorem s31c_single_collar_and_raw_fill
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} {b_B b_A : FramedDiskBoundary M K_obs}
    (B₀ : SmoothCap4D b_B) (A₀ : SmoothCap4D b_A)
    {v_pos v_neg u_pos u_neg : ClosedD2}
    (hv_pos_half : ‖(v_pos : Euc 2)‖ < 1 / 2) (hv_neg_half : ‖(v_neg : Euc 2)‖ < 1 / 2)
    (hu_pos_half : ‖(u_pos : Euc 2)‖ < 1 / 2) (hu_neg_half : ‖(u_neg : Euc 2)‖ < 1 / 2)
    (hmeet_pos : B₀.disc.core v_pos = A₀.disc.core u_pos)
    (hmeet_neg : B₀.disc.core v_neg = A₀.disc.core u_neg)
    (hsign_pos : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) v_pos.1 u_pos.1 = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) v_neg.1 u_neg.1 = -1)
    (ΦB_raw ΦA_raw : Euc 2 ≃ₜ Euc 2)
    (hΦB_cd : ContDiff ℝ ∞ ΦB_raw) (hΦB_inv : ContDiff ℝ ∞ ΦB_raw.symm)
    (hΦA_cd : ContDiff ℝ ∞ ΦA_raw) (hΦA_inv : ContDiff ℝ ∞ ΦA_raw.symm)
    (hΦB_0 : ΦB_raw (WithLp.toLp 2 ![0, 0]) = v_neg.1)
    (hΦB_1 : ΦB_raw (WithLp.toLp 2 ![1, 0]) = v_pos.1)
    (hΦA_0 : ΦA_raw (WithLp.toLp 2 ![0, 0]) = u_neg.1)
    (hΦA_1 : ΦA_raw (WithLp.toLp 2 ![1, 0]) = u_pos.1)
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    {KB_set KA_set : Set (Euc 2)}
    (hKB_ball : KB_set ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hKA_ball : KA_set ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hKB_strip : ∀ w : Euc 2, w 0 ∈ Set.Icc (-δ₀) (1 + δ₀) → |w 1| ≤ δ₀ → ΦB_raw w ∈ KB_set)
    (hKA_strip : ∀ w : Euc 2, w 0 ∈ Set.Icc (-δ₀) (1 + δ₀) → |w 1| ≤ δ₀ → ΦA_raw w ∈ KA_set)
    (hB_inj : Set.InjOn (discCoreMap4D B₀.disc) KB_set)
    (hA_inj : Set.InjOn (discCoreMap4D A₀.disc) KA_set)
    (hBA_only : ∀ v ∈ KB_set, ∀ u ∈ KA_set,
      discCoreMap4D B₀.disc v = discCoreMap4D A₀.disc u →
        (v = v_pos.1 ∧ u = u_pos.1) ∨ (v = v_neg.1 ∧ u = u_neg.1))
    {U_col U_fill : Set M} (hUcol_open : IsOpen U_col)
    (hαB_col : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      discCoreMap4D B₀.disc (ΦB_raw (WithLp.toLp 2 ![(s + 1) / 2, 0])) ∈ U_col)
    (hαA_col : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      discCoreMap4D A₀.disc (ΦA_raw (WithLp.toLp 2 ![(s + 1) / 2, 0])) ∈ U_col)
    (hB_half_fill : ∀ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 → B₀.disc.core v ∈ U_fill)
    (hA_half_fill : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → A₀.disc.core u ∈ U_fill)
    (D_seg : C(ClosedD2, M))
    (hDseg_bdy : ∀ z : BoundaryS1, D_seg (boundaryS1ToD2 z) =
      whitneySegLoop A₀.disc.core B₀.disc.core u_pos u_neg v_pos v_neg hmeet_pos.symm hmeet_neg.symm z)
    (hDseg_fill : Set.range D_seg ⊆ U_fill) :
    ∃ (φ_F φ_G : Euc 2 ≃ₜ Euc 2) (ρ_c : ℝ) (Φ_col : Euc4 → M) (f_raw : Euc 2 → M),
      0 < ρ_c ∧ ρ_c < δ₀ / 2 ∧
      ContDiff ℝ ∞ φ_F ∧ ContDiff ℝ ∞ φ_F.symm ∧
      ContDiff ℝ ∞ φ_G ∧ ContDiff ℝ ∞ φ_G.symm ∧
      φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = v_pos.1 ∧
      φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = v_neg.1 ∧
      φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = u_pos.1 ∧
      φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = u_neg.1 ∧
      (∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ → φ_F (WithLp.toLp 2 ![s, t]) ∈ KB_set) ∧
      (∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ → φ_G (WithLp.toLp 2 ![t, s]) ∈ KA_set) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ U_col ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          discCoreMap4D B₀.disc (φ_F (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          discCoreMap4D A₀.disc (φ_G (WithLp.toLp 2 ![t, s]))) ∧
      ContinuousOn f_raw parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      f_raw '' parabLens2D ⊆ U_fill := by
  classical
  -- Step 1: Normalize orientation sign by flipping transverse coordinate of `φ_F` if needed.
  let φF_pre : Euc 2 ≃ₜ Euc 2 := (s31cStripAffHomeo false false).trans ΦB_raw
  let φ_G : Euc 2 ≃ₜ Euc 2 := (s31cStripAffHomeo true false).trans ΦA_raw
  have hφFpre_cd : ContDiff ℝ ∞ φF_pre := hΦB_cd.comp (s31cStripAff_contDiff false false)
  have hφFpre_inv : ContDiff ℝ ∞ φF_pre.symm := (s31cStripAffInv_contDiff false false).comp hΦB_inv
  have hφG_cd : ContDiff ℝ ∞ φ_G := hΦA_cd.comp (s31cStripAff_contDiff true false)
  have hφG_inv : ContDiff ℝ ∞ φ_G.symm := (s31cStripAffInv_contDiff true false).comp hΦA_inv
  obtain ⟨ε_B0, hεB0_pm, hdetB0⟩ := stage3_const_sign_of_regular_plane_map φF_pre hφFpre_cd
    (s31c_homeo_bij_fderiv φF_pre hφFpre_cd hφFpre_inv)
  obtain ⟨ε_A0, hεA0_pm, hdetA0⟩ := stage3_const_sign_of_regular_plane_map φ_G hφG_cd
    (s31c_homeo_bij_fderiv φ_G hφG_cd hφG_inv)
  let needFlip : Bool := decide (ε_B0 * ε_A0 = -1)
  let φ_F : Euc 2 ≃ₜ Euc 2 := (s31cStripAffHomeo false needFlip).trans ΦB_raw
  have hφF_cd : ContDiff ℝ ∞ φ_F := hΦB_cd.comp (s31cStripAff_contDiff false needFlip)
  have hφF_inv : ContDiff ℝ ∞ φ_F.symm := (s31cStripAffInv_contDiff false needFlip).comp hΦB_inv
  have hφF_neg : φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = v_neg.1 := by
    change ΦB_raw (s31cStripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0])) = v_neg.1
    have h0 : s31cStripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0]) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [s31cStripAff]
    rw [h0]; exact hΦB_0
  have hφF_pos : φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = v_pos.1 := by
    change ΦB_raw (s31cStripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0])) = v_pos.1
    have h0 : s31cStripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [s31cStripAff]
    rw [h0]; exact hΦB_1
  have hφG_neg : φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = u_neg.1 := by
    change ΦA_raw (s31cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1])) = u_neg.1
    have h0 : s31cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1]) = WithLp.toLp 2 ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [s31cStripAff]
    rw [h0]; exact hΦA_0
  have hφG_pos : φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = u_pos.1 := by
    change ΦA_raw (s31cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1])) = u_pos.1
    have h0 : s31cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1]) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [s31cStripAff]
    rw [h0]; exact hΦA_1
  have hStripF_mem : ∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ → φ_F (WithLp.toLp 2 ![s, t]) ∈ KB_set := by
    intro s t hs ht
    have hs' := abs_le.mp hs
    refine hKB_strip (s31cStripAff false needFlip (WithLp.toLp 2 ![s, t])) ?_ ?_
    · cases needFlip <;> exact ⟨by change -δ₀ ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + δ₀; linarith⟩
    · cases needFlip
      · simpa [s31cStripAff] using ht
      · simpa [s31cStripAff, abs_neg] using ht
  have hStripG_mem : ∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ → φ_G (WithLp.toLp 2 ![t, s]) ∈ KA_set := by
    intro t s hs ht
    have hs' := abs_le.mp hs
    exact hKA_strip (s31cStripAff true false (WithLp.toLp 2 ![t, s]))
      ⟨by change -δ₀ ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + δ₀; linarith⟩
      (by simpa [s31cStripAff] using ht)
  -- Step 2: 4D strips `f_A` (`B₀ ∘ φ_F`) and `f_B` (`A₀ ∘ φ_G`).
  let f_A : Euc4 → M := fun z => B₀.disc.extMap (euc2ProdToEuc4 (φ_F (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  let f_B : Euc4 → M := fun z => A₀.disc.extMap (euc2ProdToEuc4 (φ_G (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hfA_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_A :=
    B₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hφF_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hfB_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B :=
    A₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hφG_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hlift_bij : ∀ (ψ : Euc 2 ≃ₜ Euc 2) (hψ : ContDiff ℝ ∞ ψ) (hψi : ContDiff ℝ ∞ ψ.symm)
      (z : Euc4), Function.Bijective (fderiv ℝ (fun w : Euc4 =>
        euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)) z) := by
    intro ψ hψ hψi z
    let F : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    let G : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ.symm (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hF : ContDiff ℝ ∞ F := euc2ProdToEuc4CLM.contDiff.comp ((hψ.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hG : ContDiff ℝ ∞ G := euc2ProdToEuc4CLM.contDiff.comp ((hψi.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hc := fderiv_comp z (hG.differentiable (by simp) (F z)) (hF.differentiable (by simp) z)
    have hFG : G ∘ F = id := funext fun w => by
      dsimp only [Function.comp_def, G, F, id_eq]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hFG, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hnorm_v_le1 : ∀ z : Euc4, |z 2| < δ₀ → |z 3| < δ₀ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := fun z h2 h3 => by
    have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = |z 2| ^ 2 + |z 3| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    nlinarith only [hsq, abs_nonneg (z 2), abs_nonneg (z 3), norm_nonneg (euc4ToEuc2Prod z).2,
      h2.trans hδ₀_lt, h3.trans hδ₀_lt]
  have hfA_bij : ∀ z, |z 0| < 1 + δ₀ → |z 1| < δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_A z) ∘ f_A) z) := by
    intro z h0 h1 h2 h3
    have hmem := hKB_ball (hStripF_mem (z 0) (z 1) h0.le h1.le)
    have hu1 : ‖φ_F (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle := (⟨φ_F (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp B₀.disc.contMDiff_extMap.contMDiffAt (B₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp ((hφF_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable (by simp) z)
      (hlift_bij φ_F hφF_cd hφF_inv z)
  have hfB_bij : ∀ z, |z 0| < δ₀ → |z 1| < 1 + δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := by
    intro z h0 h1 h2 h3
    have hmem := hKA_ball (hStripG_mem (z 0) (z 1) h1.le h0.le)
    have hu1 : ‖φ_G (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle := (⟨φ_G (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp A₀.disc.contMDiff_extMap.contMDiffAt (A₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp ((hφG_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable (by simp) z)
      (hlift_bij φ_G hφG_cd hφG_inv z)
  have hfA_core_eq : (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])) =
      discCoreMap4D B₀.disc ∘ φ_F := by
    funext p; dsimp only [f_A, Function.comp_def, discCoreMap4D]; congr 1
  have hfB_core_eq : (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])) =
      discCoreMap4D A₀.disc ∘ φ_G := by
    funext q; dsimp only [f_B, Function.comp_def, discCoreMap4D]; congr 1
  -- Step 3: Normalized transverse intersection signs `+1` and `-1`.
  have hdetF_eq : ∀ p : Euc 2,
      (if 0 < LinearMap.det (fderiv ℝ (φ_F : Euc 2 → Euc 2) p).toLinearMap then (1 : ℤ) else -1) = ε_A0 := by
    have hflip_rel : (φ_F : Euc 2 → Euc 2) = (φF_pre : Euc 2 → Euc 2) ∘ (flipEuc2CLE needFlip : Euc 2 → Euc 2) := by
      funext p
      change ΦB_raw (s31cStripAff false needFlip p) = ΦB_raw (s31cStripAff false false (flipEuc2 needFlip p))
      congr 1; cases needFlip <;> ext i <;> fin_cases i <;> simp [s31cStripAff, flipEuc2]
    intro p
    rw [hflip_rel]
    have hchain := fderiv_comp p (hφFpre_cd.differentiable (by simp) (flipEuc2CLE needFlip p))
      (flipEuc2CLE needFlip).differentiableAt
    have hdet_mul : LinearMap.det (fderiv ℝ ((φF_pre : Euc 2 → Euc 2) ∘ (flipEuc2CLE needFlip : Euc 2 → Euc 2)) p).toLinearMap =
        LinearMap.det (fderiv ℝ (φF_pre : Euc 2 → Euc 2) (flipEuc2 needFlip p)).toLinearMap *
          LinearMap.det (fderiv ℝ (flipEuc2CLE needFlip : Euc 2 → Euc 2) p).toLinearMap := by
      rw [hchain]; exact LinearMap.det_comp _ _
    have hdet_fl : LinearMap.det (fderiv ℝ (flipEuc2CLE needFlip : Euc 2 → Euc 2) p).toLinearMap = if needFlip then -1 else 1 := by
      rw [(flipEuc2CLE needFlip).hasFDerivAt.fderiv]
      let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
      cases needFlip <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
    set dB : ℝ := LinearMap.det (fderiv ℝ (φF_pre : Euc 2 → Euc 2) (flipEuc2 needFlip p)).toLinearMap
    have hdB_ne : dB ≠ 0 := det_ne_zero_of_bijective_euc2
      (s31c_homeo_bij_fderiv φF_pre hφFpre_cd hφFpre_inv (flipEuc2 needFlip p))
    have hdB_sgn : (if 0 < dB then (1 : ℤ) else -1) = ε_B0 := hdetB0 (flipEuc2 needFlip p)
    rw [hdet_mul, hdet_fl]
    rcases hεB0_pm with hB1 | hB1 <;> rcases hεA0_pm with hA1 | hA1
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by by_contra hle; push Not at hle; rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_left hpos]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by by_contra hle; push Not at hle; rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_right (show ¬ (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by rcases lt_or_gt_of_ne hdB_ne with hlt | hgt; exact hlt; rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_left (show (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by rcases lt_or_gt_of_ne hdB_ne with hlt | hgt; exact hlt; rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_right (not_lt.mpr hneg.le)]
  have hBcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D B₀.disc) :=
    B₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hAcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A₀.disc) :=
    A₀.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsign_trans : ∀ (p q : Euc 2),
      discCoreMap4D B₀.disc (φ_F p) = discCoreMap4D A₀.disc (φ_G q) →
      manifoldTransverseSign4D orient (discCoreMap4D B₀.disc ∘ φ_F) (discCoreMap4D A₀.disc ∘ φ_G) p q =
        manifoldTransverseSign4D orient (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) (φ_F p) (φ_G q) := by
    intro p q heq
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (s31c_chart_diff_2d hBcore_sm (φ_F p))
        (hφF_cd.differentiable (by simp) p)
        (det_ne_zero_of_bijective_euc2 (s31c_homeo_bij_fderiv φ_F hφF_cd hφF_inv p)),
      hdetF_eq p]
    have hsw1 : manifoldTransverseSign4D orient (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc ∘ φ_G) (φ_F p) q =
        manifoldTransverseSign4D orient (discCoreMap4D A₀.disc ∘ φ_G) (discCoreMap4D B₀.disc) q (φ_F p) :=
      (manifoldTransverseSign4D_swap orient (show discCoreMap4D B₀.disc (φ_F p) = (discCoreMap4D A₀.disc ∘ φ_G) q from heq)).symm
    rw [hsw1, manifoldTransverseSign4D_comp_diffeo_left orient (s31c_chart_diff_2d hAcore_sm (φ_G q))
        (hφG_cd.differentiable (by simp) q)
        (det_ne_zero_of_bijective_euc2 (s31c_homeo_bij_fderiv φ_G hφG_cd hφG_inv q)),
      hdetA0 q, manifoldTransverseSign4D_swap orient heq]
    rcases hεA0_pm with hA | hA <;> simp [hA]
  -- Step 4: Smooth 4D collar chart `(ρ_c, Φ_col)` inside `U_col`.
  have hfA_pt : ∀ (a b : ℝ),
      f_A (WithLp.toLp 2 ![a, b, (0 : ℝ), 0]) = discCoreMap4D B₀.disc (φ_F (WithLp.toLp 2 ![a, b])) :=
    fun a b => by simpa using congrFun hfA_core_eq (WithLp.toLp 2 ![a, b])
  have hfB_pt : ∀ (a b : ℝ),
      f_B (WithLp.toLp 2 ![a, b, (0 : ℝ), 0]) = discCoreMap4D A₀.disc (φ_G (WithLp.toLp 2 ![a, b])) :=
    fun a b => by simpa using congrFun hfB_core_eq (WithLp.toLp 2 ![a, b])
  have hmeet_neg4 : f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
    rw [hfA_pt, hfB_pt, hφF_neg, hφG_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hmeet_neg
  have hmeet_pos4 : f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    rw [hfA_pt, hfB_pt, hφF_pos, hφG_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hmeet_pos
  obtain ⟨ρ_c, Φ_col, hρc0, hρc_lt, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U, hΦ_F, hΦ_G⟩ :=
    exists_whitney_circle_collar_chart_4d orient hUcol_open hδ₀0 hδ₀_lt
      hfA_sm.contMDiffOn hfB_sm.contMDiffOn hfA_bij hfB_bij hmeet_neg4 hmeet_pos4
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        rw [hfA_pt, hfA_pt] at hEq
        have hφeq := hB_inj
          (hStripF_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
          (hStripF_mem s₂ 0 (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 0) (φ_F.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        rw [hfB_pt, hfB_pt] at hEq
        have hφeq := hA_inj
          (hStripG_mem 0 s₁ (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
          (hStripG_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 1) (φ_G.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        rw [hfA_pt, hfB_pt] at hEq
        rcases hBA_only _
            (hStripF_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0]) (by simp [hδ₀0.le]))
            _
            (hStripG_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0]) (by simp [hδ₀0.le]))
            hEq with ⟨hB, hA⟩ | ⟨hB, hA⟩
        · right
          rw [← hφF_pos] at hB; rw [← hφG_pos] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_F.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_G.injective hA)⟩
        · left
          rw [← hφF_neg] at hB; rw [← hφG_neg] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_F.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_G.injective hA)⟩)
      (fun s hs => by
        rw [hfA_pt]
        have hEq_aff : φ_F (WithLp.toLp 2 ![s, 0]) = ΦB_raw (WithLp.toLp 2 ![(s + 1) / 2, 0]) := by
          change ΦB_raw (s31cStripAff false needFlip (WithLp.toLp 2 ![s, 0])) = _
          congr 1; cases needFlip <;> ext i <;> fin_cases i <;> simp [s31cStripAff]
        rw [hEq_aff]; exact hαB_col s hs)
      (fun s hs => by
        rw [hfB_pt]
        have hEq_aff : φ_G (WithLp.toLp 2 ![0, s]) = ΦA_raw (WithLp.toLp 2 ![(s + 1) / 2, 0]) := by
          change ΦA_raw (s31cStripAff true false (WithLp.toLp 2 ![0, s])) = _
          congr 1
        rw [hEq_aff]; exact hαA_col s hs)
      (by
        rw [hfA_core_eq, hfB_core_eq, hsign_trans _ _ (by rw [hφF_pos, hφG_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos),
          hφF_pos, hφG_pos]; exact hsign_pos)
      (by
        rw [hfA_core_eq, hfB_core_eq, hsign_trans _ _ (by rw [hφF_neg, hφG_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg),
          hφF_neg, hφG_neg]; exact hsign_neg)
  -- Step 5: Direct convex boundary homotopy in `ball 0 (1/2)` from `Φ_col ∘ close3ParabLensBdryParam`
  -- to `whitneySegLoop A₀ B₀ u_pos u_neg v_pos v_neg` (matching orientations directly!).
  let γ_col : C(BoundaryS1, M) :=
    ⟨fun z => Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0]),
      hΦ_sm.continuousOn.comp_continuous
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
          · change Continuous (fun z => (close3ParabLensBdryParam z) 1)
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp close3ParabLensBdryParam_continuous
          · exact continuous_const))
        (fun z => Metric.self_subset_thickening hρc0 _
          ⟨rfl, rfl, (close3ParabLensBdryParam_mem z).1, (close3ParabLensBdryParam_mem z).2⟩)⟩
  let H_hom_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s : ℝ := p.1
    let z : BoundaryS1 := p.2
    let x0 : ℝ := (z.1 : Euc 2) 0
    let tseg : ℝ := (1 - x0) / 2
    if 0 ≤ (z.1 : Euc 2) 1 then
      discCoreMap4D A₀.disc ((1 - s) • φ_G (WithLp.toLp 2 ![0, x0]) +
        s • ((1 - tseg) • u_pos.1 + tseg • u_neg.1))
    else
      discCoreMap4D B₀.disc ((1 - s) • φ_F (WithLp.toLp 2 ![x0, 0]) +
        s • ((1 - tseg) • v_pos.1 + tseg • v_neg.1))
  have hHhom_cont : Continuous H_hom_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D A₀.disc ((1 - (p.1 : ℝ)) • φ_G (WithLp.toLp 2 ![0, (p.2.1 : Euc 2) 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • u_pos.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • u_neg.1))) :=
      hAcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_G.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact hz0_c])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D B₀.disc ((1 - (p.1 : ℝ)) • φ_F (WithLp.toLp 2 ![(p.2.1 : Euc 2) 0, 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • v_pos.1 + ((1 - (p.2.1 : Euc 2) 0) / 2) • v_neg.1))) :=
      hBcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_F.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact hz0_c; exact continuous_const])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]; rw [ite_eq_left (show 0 ≤ (p.2.1 : Euc 2) 1 from hp)]
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 p.2
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (p.2.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1 | hx1
          · simp only [hx1, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, hφG_pos, hφF_pos]
            have h1s : (1 - (p.1 : ℝ)) • u_pos.1 + (p.1 : ℝ) • u_pos.1 = u_pos.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2s : (1 - (p.1 : ℝ)) • v_pos.1 + (p.1 : ℝ) • v_pos.1 = v_pos.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [h1s, h2s, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos.symm
          · simp only [hx1, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num, sub_self,
              zero_smul, one_smul, zero_add, hφG_neg, hφF_neg]
            have h1s : (1 - (p.1 : ℝ)) • u_neg.1 + (p.1 : ℝ) • u_neg.1 = u_neg.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2s : (1 - (p.1 : ℝ)) • v_neg.1 + (p.1 : ℝ) • v_neg.1 = v_neg.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [h1s, h2s, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg.symm
        · rw [ite_eq_right h1]
  let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_hom_fun, hHhom_cont⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_col z := by
    intro z
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    change H_hom_fun (0, z) = Φ_col (WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0])
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hG := hΦ_G 0 ((z.1 : Euc 2) 0) (by linarith) (by simp; positivity)
      have hpb : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), (z.1 : Euc 2) 0]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetG, close3ParabLensBdryParam, hz1]
      rw [← hpb, hG]
      exact (congrFun hfB_core_eq (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])).symm
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hF := hΦ_F ((z.1 : Euc 2) 0) 0 (by linarith) (by simp; positivity)
      have hpb : parabSheetF (WithLp.toLp 2 ![(z.1 : Euc 2) 0, (0 : ℝ)]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetF, close3ParabLensBdryParam, hz1]
      rw [← hpb, hF]
      exact (congrFun hfA_core_eq (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])).symm
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_seg (boundaryS1ToD2 z) := by
    intro z
    rw [hDseg_bdy z]
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    change H_hom_fun (1, z) = _
    dsimp only [H_hom_fun, whitneySegLoop, ContinuousMap.coe_mk]
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    split_ifs with hz1
    · exact discCoreMap4D_eq_core A₀.disc (closedD2Seg u_pos u_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
    · exact discCoreMap4D_eq_core B₀.disc (closedD2Seg v_pos v_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
  have hHhom_sub : Set.range H_hom ⊆ U_fill := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hconv : ∀ (t a b c : ℝ), 0 ≤ t → t ≤ 1 → a < c → b < c →
        (1 - t) * a + t * b < (1 - t) * c + t * c := fun t a b c ht0' ht1' ha hb => by
      by_cases ht : t = 0
      · rw [ht]; linarith
      · nlinarith only [lt_of_le_of_ne ht0' (Ne.symm ht), ht1', ha, hb]
    change H_hom_fun (s, z) ∈ U_fill
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · have h1 : ‖φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKA_ball (hStripG_mem 0 ((z.1 : Euc 2) 0) (by linarith) (by simp [hδ₀0.le])))
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖u_pos.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖u_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - (1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) + ((1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) :=
              hconv _ _ _ _ ht0 ht1 hu_pos_half hu_neg_half
          _ = 1 / 2 := by ring
      have h3 : ‖(1 - (s : ℝ)) • φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) := hconv _ _ _ _ hs0 hs1 h1 h2
          _ = 1 / 2 := by ring
      let u : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core A₀.disc u]; exact hA_half_fill u h3
    · have h1 : ‖φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKB_ball (hStripF_mem ((z.1 : Euc 2) 0) 0 (by linarith) (by simp [hδ₀0.le])))
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1‖ + ‖((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖v_pos.1‖ + ((1 - (z.1 : Euc 2) 0) / 2) * ‖v_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - (1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) + ((1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) :=
              hconv _ _ _ _ ht0 ht1 hv_pos_half hv_neg_half
          _ = 1 / 2 := by ring
      have h3 : ‖(1 - (s : ℝ)) • φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 + ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) := hconv _ _ _ _ hs0 hs1 h1 h2
          _ = 1 / 2 := by ring
      let v : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core B₀.disc v]; exact hB_half_fill v h3
  obtain ⟨D_bdry, hDbdry_bdy, hDbdry_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D_seg γ_col H_hom hH0 hH1
  obtain ⟨f_raw, hf_cont, hf_bdry, hf_sub⟩ := s31c_bdry_fill_to_lens D_bdry hDbdry_bdy
  refine ⟨φ_F, φ_G, ρ_c, Φ_col, f_raw, hρc0, hρc_lt,
    hφF_cd, hφF_inv, hφG_cd, hφG_inv, hφF_pos, hφF_neg, hφG_pos, hφG_neg,
    hStripF_mem, hStripG_mem, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U,
    fun s t hs ht => (hΦ_F s t hs ht).trans (congrFun hfA_core_eq (WithLp.toLp 2 ![s, t])),
    fun t s hs ht => (hΦ_G t s hs ht).trans (congrFun hfB_core_eq (WithLp.toLp 2 ![t, s])),
    hf_cont, hf_bdry, ?_⟩
  rintro y hy
  rcases hf_sub hy with ⟨w, rfl⟩
  rcases hDbdry_sub w with h1 | h2
  · exact hDseg_fill h1
  · exact hHhom_sub h2

end StageBHelpers

/-! ## Section 4: Global Step B Theorem (`s31c_stageB_collar_and_raw_fill`) -/

section StageBGlobal

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL STEP B BUILDER (`s31c_stageB_collar_and_raw_fill`)**:
From any Stage-0 clean top-cap family `C0 : Sub32Stage0CleanCaps`, builds the complete Step B
collar + strip-homeo + raw `(1/10)`-shell filling package `S31CStageBRawCollars`. -/
theorem s31c_stageB_collar_and_raw_fill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (C0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W) :
    Nonempty (S31CStageBRawCollars η_fill Qv hLift S1 S2_r1 W C0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hMB_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (W.M_B k).disc.framing :=
    (sub32_lf_families Qv hLift S1 S2_r1 W.M_B W.validMB.hSmall (extra05_topCap S2_r1) W.hTop_small).1
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 => Set.range (C0.topCap0 t).disc.framing :=
    C0.hTop0_lf
  -- 1. Build countable pairing index `Idx` from `+1`-sign hits of `C0.hTop0_pair`.
  let HitSet (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | (C0.topCap0 t).disc.core p.1 = (W.M_B k).disc.core p.2}
  let sgnOf (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (C0.topCap0 t).disc) (discCoreMap4D (W.M_B k).disc) p.1.1 p.2.1
  let Idx : Type := Σ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1),
    {p : HitSet k t // sgnOf k t p.1 = 1}
  let capBIdx : Idx → Qv.Q.S.κ := fun i => i.1
  let topIdx : Idx → Extra05TopCapIdx S2_r1 := fun i => i.2.1
  let uPos : Idx → ClosedD2 := fun i => i.2.2.1.1.1
  let vPos : Idx → ClosedD2 := fun i => i.2.2.1.1.2
  let negPt (i : Idx) : HitSet (capBIdx i) (topIdx i) := (C0.hTop0_pair (capBIdx i) (topIdx i)).inv i.2.2.1
  let uNeg : Idx → ClosedD2 := fun i => (negPt i).1.1
  let vNeg : Idx → ClosedD2 := fun i => (negPt i).1.2
  have hHitPos : ∀ i : Idx, (C0.topCap0 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i) :=
    fun i => i.2.2.1.2
  have hHitNeg : ∀ i : Idx, (C0.topCap0 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i) :=
    fun i => (negPt i).2
  have hPos_half : ∀ i : Idx, ‖(uPos i : Euc 2)‖ < 1 / 2 ∧ ‖(vPos i : Euc 2)‖ < 1 / 2 :=
    fun i => C0.hTop0_hit_inner (capBIdx i) (topIdx i) (uPos i) (vPos i) (hHitPos i)
  have hNeg_half : ∀ i : Idx, ‖(uNeg i : Euc 2)‖ < 1 / 2 ∧ ‖(vNeg i : Euc 2)‖ < 1 / 2 :=
    fun i => C0.hTop0_hit_inner (capBIdx i) (topIdx i) (uNeg i) (vNeg i) (hHitNeg i)
  have hSgnPos_TA : ∀ i : Idx, sgnOf (capBIdx i) (topIdx i) (uPos i, vPos i) = 1 :=
    fun i => i.2.2.2
  have hSgnNeg_TA : ∀ i : Idx, sgnOf (capBIdx i) (topIdx i) (uNeg i, vNeg i) = -1 := fun i => by
    have hopp := (C0.hTop0_pair (capBIdx i) (topIdx i)).opposite i.2.2.1
    change sgnOf (capBIdx i) (topIdx i) (uNeg i, vNeg i) = - sgnOf (capBIdx i) (topIdx i) (uPos i, vPos i) at hopp
    rw [hopp, hSgnPos_TA i]
  have hOppSign : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (C0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
      - manifoldTransverseSign4D P.orient
        (discCoreMap4D (C0.topCap0 (topIdx i)).disc) (discCoreMap4D (W.M_B (capBIdx i)).disc) (uNeg i).1 (vNeg i).1 :=
    fun i => by
      change sgnOf (capBIdx i) (topIdx i) (uPos i, vPos i) = - sgnOf (capBIdx i) (topIdx i) (uNeg i, vNeg i)
      rw [hSgnPos_TA i, hSgnNeg_TA i]; norm_num
  have hSignPos : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (W.M_B (capBIdx i)).disc) (discCoreMap4D (C0.topCap0 (topIdx i)).disc) (vPos i).1 (uPos i).1 = 1 :=
    fun i => by
      have heq : discCoreMap4D (W.M_B (capBIdx i)).disc (vPos i).1 =
          discCoreMap4D (C0.topCap0 (topIdx i)).disc (uPos i).1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hHitPos i).symm
      rw [← manifoldTransverseSign4D_swap P.orient heq]; exact hSgnPos_TA i
  have hSignNeg : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (W.M_B (capBIdx i)).disc) (discCoreMap4D (C0.topCap0 (topIdx i)).disc) (vNeg i).1 (uNeg i).1 = -1 :=
    fun i => by
      have heq : discCoreMap4D (W.M_B (capBIdx i)).disc (vNeg i).1 =
          discCoreMap4D (C0.topCap0 (topIdx i)).disc (uNeg i).1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hHitNeg i).symm
      rw [← manifoldTransverseSign4D_swap P.orient heq]; exact hSgnNeg_TA i
  have hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
      (C0.topCap0 t).disc.core u = (W.M_B k).disc.core v →
        ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
          ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i)) := by
    intro k t u v hEq
    let p : HitSet k t := ⟨(u, v), hEq⟩
    have habs : |sgnOf k t p.1| = 1 := (C0.hTop0_pair k t).sign_abs p
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h1 | hm1
    · exact ⟨⟨k, t, ⟨p, h1⟩⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · let q := (C0.hTop0_pair k t).inv p
      have hq1 : sgnOf k t q.1 = 1 := by
        have hopp := (C0.hTop0_pair k t).opposite p
        change sgnOf k t q.1 = - sgnOf k t p.1 at hopp
        omega
      refine ⟨⟨k, t, ⟨q, hq1⟩⟩, rfl, rfl, Or.inr ?_⟩
      have hinv : (C0.hTop0_pair k t).inv q = p := (C0.hTop0_pair k t).involutive p
      exact ⟨congrArg (fun x : HitSet k t => x.1.1) hinv.symm,
        congrArg (fun x : HitSet k t => x.1.2) hinv.symm⟩
  -- 2. Prove finiteness of `capBIdx` fibers (`I_B k`), `topIdx` fibers (`I_A t`), and countability of `Idx`.
  have hIB_fin : ∀ k : Qv.Q.S.κ, {i : Idx | capBIdx i = k}.Finite := fun k => by
    let S_T : Set (Extra05TopCapIdx S2_r1) :=
      {t | (Set.range (C0.topCap0 t).disc.framing ∩ Set.range (W.M_B k).disc.framing).Nonempty}
    have hST_fin : S_T.Finite :=
      hTop_lf.finite_nonempty_inter_compact (isCompact_range (W.M_B k).disc.framing.continuous)
    have hFinT : ∀ t ∈ S_T, ({i : Idx | capBIdx i = k ∧ topIdx i = t}).Finite := fun t _ => by
      let f : {i : Idx | capBIdx i = k ∧ topIdx i = t} → ClosedD2 × ClosedD2 :=
        fun x => (uPos x.1, vPos x.1)
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨k₁, t₁, ⟨p₁, hp₁⟩⟩, hk₁, ht₁⟩ ⟨⟨k₂, t₂, ⟨p₂, hp₂⟩⟩, hk₂, ht₂⟩ hEq
        dsimp only [capBIdx, topIdx] at hk₁ ht₁ hk₂ ht₂
        subst hk₁; subst ht₁; subst hk₂; subst ht₂
        apply Subtype.ext
        have hp_eq : p₁ = p₂ := Subtype.ext hEq
        subst hp_eq; rfl
      have hf_sub : Set.range f ⊆ HitSet k t := by
        rintro _ ⟨⟨⟨k₁, t₁, ⟨p₁, _⟩⟩, hk₁, ht₁⟩, rfl⟩
        dsimp only [capBIdx, topIdx] at hk₁ ht₁
        subst hk₁; subst ht₁; exact p₁.2
      have : Finite (HitSet k t) := (C0.hTop0_pair k t).finite.to_subtype
      have : Finite {i : Idx | capBIdx i = k ∧ topIdx i = t} :=
        Finite.of_injective (fun x => (⟨f x, hf_sub ⟨x, rfl⟩⟩ : HitSet k t)) (fun a b h =>
          hf_inj (congrArg Subtype.val h))
      exact Set.toFinite _
    refine (hST_fin.biUnion hFinT).subset fun i hi => ?_
    refine Set.mem_iUnion₂.mpr ⟨topIdx i, ?_, hi, rfl⟩
    refine ⟨(C0.topCap0 (topIdx i)).disc.core (uPos i),
      (C0.topCap0 (topIdx i)).disc.range_core_subset ⟨uPos i, rfl⟩, ?_⟩
    rw [hHitPos i, hi]; exact (W.M_B k).disc.range_core_subset ⟨vPos i, rfl⟩
  have hIA_fin : ∀ t : Extra05TopCapIdx S2_r1, {i : Idx | topIdx i = t}.Finite := fun t => by
    let S_B : Set Qv.Q.S.κ :=
      {k | (Set.range (W.M_B k).disc.framing ∩ Set.range (C0.topCap0 t).disc.framing).Nonempty}
    have hSB_fin : S_B.Finite :=
      hMB_lf.finite_nonempty_inter_compact (isCompact_range (C0.topCap0 t).disc.framing.continuous)
    have hFinK : ∀ k ∈ S_B, ({i : Idx | capBIdx i = k ∧ topIdx i = t}).Finite := fun k _ =>
      (hIB_fin k).subset fun _ h => h.1
    refine (hSB_fin.biUnion hFinK).subset fun i hi => ?_
    refine Set.mem_iUnion₂.mpr ⟨capBIdx i, ?_, rfl, hi⟩
    refine ⟨(W.M_B (capBIdx i)).disc.core (vPos i),
      (W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩, ?_⟩
    rw [← hHitPos i, hi]; exact (C0.topCap0 t).disc.range_core_subset ⟨uPos i, rfl⟩
  have hκ_cnt : Countable Qv.Q.S.κ :=
    swarmW09B_countable_of_locallyFinite_nonempty hMB_lf fun k =>
      ⟨(W.M_B k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩,
        (W.M_B k).disc.range_core_subset ⟨_, rfl⟩⟩
  have hIdx_cnt : Countable Idx := by
    have hSub : ∀ k : Qv.Q.S.κ, Countable {i : Idx // capBIdx i = k} :=
      fun k => (hIB_fin k).countable
    let e : Idx ≃ Σ k : Qv.Q.S.κ, {i : Idx // capBIdx i = k} :=
      { toFun := fun i => ⟨capBIdx i, ⟨i, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨k, ⟨i, hi⟩⟩ => by subst hi; rfl }
    exact Countable.of_equiv _ e.symm
  -- 3. Globally distinct endpoints per `k` (on `M_B k`) and per `t` (on `topCap0 t`).
  have hEq_of_vHit : ∀ (i j : Idx), capBIdx i = capBIdx j →
      (vPos i = vPos j → i = j) ∧ (vNeg i = vNeg j → i = j) ∧ (vNeg i ≠ vPos j) := by
    intro i j hk
    rcases i with ⟨k₁, t₁, ⟨p₁, hp₁⟩⟩
    rcases j with ⟨k₂, t₂, ⟨p₂, hp₂⟩⟩
    dsimp only [capBIdx, topIdx, uPos, vPos, uNeg, vNeg, negPt] at hk ⊢
    subst hk
    refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
    · have ht_eq : t₁ = t₂ := by
        by_contra hne
        exact C0.hNo_triple_top_top_MB k₁ t₁ t₂ hne p₁.1.1 p₂.1.1 p₁.1.2 p₁.2 (hv ▸ p₂.2)
      subst ht_eq
      have hu_eq : p₁.1.1 = p₂.1.1 :=
        (C0.hNo_DP_top_on_MB k₁ t₁ p₁.1.1 p₁.1.2 p₁.2 p₂.1.1 (p₂.2.trans (hv ▸ p₁.2.symm))).symm
      have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hu_eq hv)
      subst hp_eq; rfl
    · let q₁ := (C0.hTop0_pair k₁ t₁).inv p₁
      let q₂ := (C0.hTop0_pair k₁ t₂).inv p₂
      have ht_eq : t₁ = t₂ := by
        by_contra hne
        exact C0.hNo_triple_top_top_MB k₁ t₁ t₂ hne q₁.1.1 q₂.1.1 q₁.1.2 q₁.2 (hv ▸ q₂.2)
      subst ht_eq
      have hu_eq : q₁.1.1 = q₂.1.1 :=
        (C0.hNo_DP_top_on_MB k₁ t₁ q₁.1.1 q₁.1.2 q₁.2 q₂.1.1 (q₂.2.trans (hv ▸ q₁.2.symm))).symm
      have hq_eq : q₁ = q₂ := Subtype.ext (Prod.ext hu_eq hv)
      have hp_eq : p₁ = p₂ := by
        have h1 := (C0.hTop0_pair k₁ t₁).involutive p₁
        have h2 := (C0.hTop0_pair k₁ t₁).involutive p₂
        rw [← h1, ← h2]; exact congrArg (C0.hTop0_pair k₁ t₁).inv hq_eq
      subst hp_eq; rfl
    · let q₁ := (C0.hTop0_pair k₁ t₁).inv p₁
      have ht_eq : t₁ = t₂ := by
        by_contra hne
        exact C0.hNo_triple_top_top_MB k₁ t₁ t₂ hne q₁.1.1 p₂.1.1 q₁.1.2 q₁.2 (hv ▸ p₂.2)
      subst ht_eq
      have hu_eq : q₁.1.1 = p₂.1.1 :=
        (C0.hNo_DP_top_on_MB k₁ t₁ q₁.1.1 q₁.1.2 q₁.2 p₂.1.1 (p₂.2.trans (hv ▸ q₁.2.symm))).symm
      have hqp : q₁ = p₂ := Subtype.ext (Prod.ext hu_eq hv)
      have hs1 : sgnOf k₁ t₁ q₁.1 = -1 := by
        have hopp := (C0.hTop0_pair k₁ t₁).opposite p₁
        change sgnOf k₁ t₁ q₁.1 = - sgnOf k₁ t₁ p₁.1 at hopp
        rw [hopp, hp₁]
      rw [hqp] at hs1; omega
  have hEq_of_uHit : ∀ (i j : Idx), topIdx i = topIdx j →
      (uPos i = uPos j → i = j) ∧ (uNeg i = uNeg j → i = j) ∧ (uNeg i ≠ uPos j) := by
    intro i j ht
    rcases i with ⟨k₁, t₁, ⟨p₁, hp₁⟩⟩
    rcases j with ⟨k₂, t₂, ⟨p₂, hp₂⟩⟩
    dsimp only [capBIdx, topIdx, uPos, vPos, uNeg, vNeg, negPt] at ht ⊢
    subst ht
    refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
    · have hk_eq : k₁ = k₂ := by
        by_contra hne
        exact C0.hNo_triple_top_MB_MB k₁ k₂ t₁ hne p₁.1.1 p₁.1.2 p₂.1.2 p₁.2 (hu ▸ p₂.2)
      subst hk_eq
      have hv_eq : p₁.1.2 = p₂.1.2 :=
        (C0.hNo_DP_MB_on_top k₁ t₁ p₁.1.1 p₁.1.2 p₁.2 p₂.1.2 (p₂.2.symm.trans (hu ▸ p₁.2))).symm
      have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hu hv_eq)
      subst hp_eq; rfl
    · let q₁ := (C0.hTop0_pair k₁ t₁).inv p₁
      let q₂ := (C0.hTop0_pair k₂ t₁).inv p₂
      have hk_eq : k₁ = k₂ := by
        by_contra hne
        exact C0.hNo_triple_top_MB_MB k₁ k₂ t₁ hne q₁.1.1 q₁.1.2 q₂.1.2 q₁.2 (hu ▸ q₂.2)
      subst hk_eq
      have hv_eq : q₁.1.2 = q₂.1.2 :=
        (C0.hNo_DP_MB_on_top k₁ t₁ q₁.1.1 q₁.1.2 q₁.2 q₂.1.2 (q₂.2.symm.trans (hu ▸ q₁.2))).symm
      have hq_eq : q₁ = q₂ := Subtype.ext (Prod.ext hu hv_eq)
      have hp_eq : p₁ = p₂ := by
        have h1 := (C0.hTop0_pair k₁ t₁).involutive p₁
        have h2 := (C0.hTop0_pair k₁ t₁).involutive p₂
        rw [← h1, ← h2]; exact congrArg (C0.hTop0_pair k₁ t₁).inv hq_eq
      subst hp_eq; rfl
    · let q₁ := (C0.hTop0_pair k₁ t₁).inv p₁
      have hk_eq : k₁ = k₂ := by
        by_contra hne
        exact C0.hNo_triple_top_MB_MB k₁ k₂ t₁ hne q₁.1.1 q₁.1.2 p₂.1.2 q₁.2 (hu ▸ p₂.2)
      subst hk_eq
      have hv_eq : q₁.1.2 = p₂.1.2 :=
        (C0.hNo_DP_MB_on_top k₁ t₁ q₁.1.1 q₁.1.2 q₁.2 p₂.1.2 (p₂.2.symm.trans (hu ▸ q₁.2))).symm
      have hqp : q₁ = p₂ := Subtype.ext (Prod.ext hu hv_eq)
      have hs1 : sgnOf k₁ t₁ q₁.1 = -1 := by
        have hopp := (C0.hTop0_pair k₁ t₁).opposite p₁
        change sgnOf k₁ t₁ q₁.1 = - sgnOf k₁ t₁ p₁.1 at hopp
        rw [hopp, hp₁]
      rw [hqp] at hs1; omega
  -- 4. Simultaneously route ALL strips on each `W.M_B k` avoiding self-DPs and `M_B`-crossings (`Z_B k`).
  let Z_B (k : Qv.Q.S.κ) : Set (Euc 2) :=
    (fun p : ClosedD2 × ClosedD2 => p.1.1) '' (W.M_B k).disc.doublePoints ∪
    ⋃ l : {l : Qv.Q.S.κ // l ≠ k},
      (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
        {p : ClosedD2 × ClosedD2 | (W.M_B k).disc.core p.1 = (W.M_B l.1).disc.core p.2}
  have hZB_fin : ∀ k : Qv.Q.S.κ, (Z_B k).Finite := fun k => by
    refine ((W.hMB_finDP k).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).union ?_
    let S_l : Set {l : Qv.Q.S.κ // l ≠ k} :=
      {l | (Set.range (W.M_B l.1).disc.framing ∩ Set.range (W.M_B k).disc.framing).Nonempty}
    have hSl_fin : S_l.Finite :=
      (hMB_lf.comp_injective Subtype.val_injective).finite_nonempty_inter_compact
        (isCompact_range (W.M_B k).disc.framing.continuous)
    have hBi : (⋃ l ∈ S_l,
        (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
          {p : ClosedD2 × ClosedD2 | (W.M_B k).disc.core p.1 = (W.M_B l.1).disc.core p.2}).Finite :=
      hSl_fin.biUnion fun l _ =>
        (W.hMB_finCross k l.1 l.2.symm).image (fun p : ClosedD2 × ClosedD2 => p.1.1)
    exact hBi.subset fun w hw => by
      rcases Set.mem_iUnion.mp hw with ⟨l, ⟨p, hp, rfl⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨l, ⟨(W.M_B k).disc.core p.1,
        hp ▸ (W.M_B l.1).disc.range_core_subset ⟨p.2, rfl⟩,
        (W.M_B k).disc.range_core_subset ⟨p.1, rfl⟩⟩, ⟨p, hp, rfl⟩⟩
  have hZB_avoid_hit : ∀ (i : Idx), (vPos i).1 ∉ Z_B (capBIdx i) ∧ (vNeg i).1 ∉ Z_B (capBIdx i) := by
    intro i
    have haux : ∀ (u v : ClosedD2), (C0.topCap0 (topIdx i)).disc.core u = (W.M_B (capBIdx i)).disc.core v →
        v.1 ∉ Z_B (capBIdx i) := by
      intro u v hEq hZ
      rcases hZ with ⟨⟨v₁, v₂⟩, ⟨hne, hdp⟩, hv1⟩ | hCr
      · have hvv : v₁ = v := Subtype.ext hv1
        subst hvv
        exact hne (C0.hNo_DP_MB_on_top (capBIdx i) (topIdx i) u v₁ hEq v₂ hdp.symm).symm
      · rcases Set.mem_iUnion.mp hCr with ⟨l, ⟨⟨v₁, v₂⟩, hcr, hv1⟩⟩
        have hvv : v₁ = v := Subtype.ext hv1
        subst hvv
        exact C0.hNo_triple_top_MB_MB (capBIdx i) l.1 (topIdx i) l.2.symm u v₁ v₂ hEq (hEq.trans hcr)
    exact ⟨haux (uPos i) (vPos i) (hHitPos i), haux (uNeg i) (vNeg i) (hHitNeg i)⟩
  have hRouteB : ∀ k : Qv.Q.S.κ,
      ∃ (eB : Fin (Nat.card {i : Idx // capBIdx i = k}) ≃ {i : Idx // capBIdx i = k})
        (ΦB : Fin (Nat.card {i : Idx // capBIdx i = k}) → (Euc 2 ≃ₜ Euc 2))
        (εB : ℝ) (KB : Fin (Nat.card {i : Idx // capBIdx i = k}) → Set (Euc 2)),
        0 < εB ∧ εB ≤ 1 / 8 ∧
        (∀ r, ContDiff ℝ ∞ (ΦB r)) ∧ (∀ r, ContDiff ℝ ∞ (ΦB r).symm) ∧
        (∀ r, ΦB r (WithLp.toLp 2 ![0, 0]) = (vNeg (eB r).1).1) ∧
        (∀ r, ΦB r (WithLp.toLp 2 ![1, 0]) = (vPos (eB r).1).1) ∧
        (∀ r, KB r ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ r, Disjoint (KB r) (Z_B k)) ∧
        Pairwise (fun r₁ r₂ => Disjoint (KB r₁) (KB r₂)) ∧
        (∀ r (w : Euc 2), w 0 ∈ Set.Icc (-εB) (1 + εB) → |w 1| ≤ εB → ΦB r w ∈ KB r) := by
    intro k
    have : Finite {i : Idx // capBIdx i = k} := (hIB_fin k).to_subtype
    let eB : Fin (Nat.card {i : Idx // capBIdx i = k}) ≃ {i : Idx // capBIdx i = k} :=
      (Finite.equivFin {i : Idx // capBIdx i = k}).symm
    obtain ⟨ΦB, εB, KB, hε0, hεle, hcd, hinv, h0, h1, _, hball, hZ, hpw, hstr⟩ :=
      exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2)
        (Nat.card {i : Idx // capBIdx i = k})
        (fun r => (vNeg (eB r).1).1) (fun r => (vPos (eB r).1).1) (hZB_fin k)
        (fun r => ⟨mem_ball_zero_iff.mpr (hNeg_half (eB r).1).2, mem_ball_zero_iff.mpr (hPos_half (eB r).1).2⟩)
        (fun r => ⟨by have h := (hZB_avoid_hit (eB r).1).2; rwa [(eB r).2] at h,
          by have h := (hZB_avoid_hit (eB r).1).1; rwa [(eB r).2] at h⟩)
        (fun r₁ r₂ h => (hEq_of_vHit (eB r₁).1 (eB r₂).1 ((eB r₁).2.trans (eB r₂).2.symm)).2.2 (Subtype.ext h))
        (fun r₁ r₂ hne =>
          ⟨fun h => hne (eB.injective (Subtype.ext ((hEq_of_vHit _ _ ((eB r₁).2.trans (eB r₂).2.symm)).2.1 (Subtype.ext h)))),
           fun h => hne (eB.injective (Subtype.ext ((hEq_of_vHit _ _ ((eB r₁).2.trans (eB r₂).2.symm)).1 (Subtype.ext h))))⟩)
    exact ⟨eB, ΦB, εB, KB, hε0, hεle, hcd, hinv, h0, h1, hball, hZ, hpw, hstr⟩
  choose eB ΦB εB KB hεB0 hεBle hΦB_cd hΦB_inv hΦB_0 hΦB_1 hKB_ball hKB_Z hKB_pw hKB_strip using hRouteB
  -- 5. Simultaneously route ALL strips on each `C0.topCap0 t` avoiding self-DPs, `topCap0`-crossings,
  -- and the finitely many inner Whitney-core hits (`C0.hTop0_finWhitney_half`) (`Z_A t`).
  let Z_A (t : Extra05TopCapIdx S2_r1) : Set (Euc 2) :=
    ((fun p : ClosedD2 × ClosedD2 => p.1.1) '' (C0.topCap0 t).disc.doublePoints ∪
    ⋃ t' : {t' : Extra05TopCapIdx S2_r1 // t' ≠ t},
      (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
        {p : ClosedD2 × ClosedD2 | (C0.topCap0 t).disc.core p.1 = (C0.topCap0 t'.1).disc.core p.2}) ∪
    ⋃ l : Qv.Q.S.κ,
      Subtype.val '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 ∧
        (C0.topCap0 t).disc.core u ∈ Set.range (Qv.Q.S.whitney l).core}
  have hZA_fin : ∀ t : Extra05TopCapIdx S2_r1, (Z_A t).Finite := fun t => by
    refine (((C0.hTop0_finDP t).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).union ?_).union ?_
    · let S_t : Set {t' : Extra05TopCapIdx S2_r1 // t' ≠ t} :=
        {t' | (Set.range (C0.topCap0 t'.1).disc.framing ∩ Set.range (C0.topCap0 t).disc.framing).Nonempty}
      have hSt_fin : S_t.Finite :=
        (hTop_lf.comp_injective Subtype.val_injective).finite_nonempty_inter_compact
          (isCompact_range (C0.topCap0 t).disc.framing.continuous)
      have hBi : (⋃ t' ∈ S_t,
          (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
            {p : ClosedD2 × ClosedD2 | (C0.topCap0 t).disc.core p.1 = (C0.topCap0 t'.1).disc.core p.2}).Finite :=
        hSt_fin.biUnion fun t' _ =>
          (C0.hTop0_finCross t t'.1 t'.2.symm).image (fun p : ClosedD2 × ClosedD2 => p.1.1)
      exact hBi.subset fun w hw => by
        rcases Set.mem_iUnion.mp hw with ⟨t', ⟨p, hp, rfl⟩⟩
        exact Set.mem_iUnion₂.mpr ⟨t', ⟨(C0.topCap0 t).disc.core p.1,
          hp ▸ (C0.topCap0 t'.1).disc.range_core_subset ⟨p.2, rfl⟩,
          (C0.topCap0 t).disc.range_core_subset ⟨p.1, rfl⟩⟩, ⟨p, hp, rfl⟩⟩
    · let S_W : Set Qv.Q.S.κ :=
        {l | (Set.range (Qv.Q.S.whitney l).framing ∩ Set.range (C0.topCap0 t).disc.framing).Nonempty}
      have hSW_fin : S_W.Finite :=
        Qv.Q.S.whitney_lf.finite_nonempty_inter_compact
          (isCompact_range (C0.topCap0 t).disc.framing.continuous)
      refine (hSW_fin.biUnion fun l _ => (C0.hTop0_finWhitney_half t l).image Subtype.val).subset ?_
      rintro w hw
      rcases Set.mem_iUnion.mp hw with ⟨l, ⟨u, ⟨hu_lt, hu_w⟩, rfl⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨l, ⟨(C0.topCap0 t).disc.core u,
        (Qv.Q.S.whitney l).range_core_subset hu_w, (C0.topCap0 t).disc.range_core_subset ⟨u, rfl⟩⟩,
        ⟨u, ⟨hu_lt, hu_w⟩, rfl⟩⟩
  have hZA_avoid_hit : ∀ (i : Idx), (uPos i).1 ∉ Z_A (topIdx i) ∧ (uNeg i).1 ∉ Z_A (topIdx i) := by
    intro i
    have haux : ∀ (u v : ClosedD2), (C0.topCap0 (topIdx i)).disc.core u = (W.M_B (capBIdx i)).disc.core v →
        u.1 ∉ Z_A (topIdx i) := by
      intro u v hEq hZ
      rcases hZ with (⟨⟨u₁, u₂⟩, ⟨hne, hdp⟩, hu1⟩ | hCr) | hWh
      · have huu : u₁ = u := Subtype.ext hu1
        subst huu
        exact hne (C0.hNo_DP_top_on_MB (capBIdx i) (topIdx i) u₁ v hEq u₂ hdp.symm).symm
      · rcases Set.mem_iUnion.mp hCr with ⟨t', ⟨⟨u₁, u₂⟩, hcr, hu1⟩⟩
        have huu : u₁ = u := Subtype.ext hu1
        subst huu
        exact C0.hNo_triple_top_top_MB (capBIdx i) (topIdx i) t'.1 t'.2.symm u₁ u₂ v hEq (hcr.symm.trans hEq)
      · rcases Set.mem_iUnion.mp hWh with ⟨l, ⟨u₁, ⟨_, hu_w⟩, hu1⟩⟩
        have huu : u₁ = u := Subtype.ext hu1
        subst huu
        rw [hEq] at hu_w
        exact Set.disjoint_left.mp (W.validMB.hWhitneyCore (capBIdx i) l) ⟨v, rfl⟩ hu_w
    exact ⟨haux (uPos i) (vPos i) (hHitPos i), haux (uNeg i) (vNeg i) (hHitNeg i)⟩
  have hRouteA : ∀ t : Extra05TopCapIdx S2_r1,
      ∃ (eA : Fin (Nat.card {i : Idx // topIdx i = t}) ≃ {i : Idx // topIdx i = t})
        (ΦA : Fin (Nat.card {i : Idx // topIdx i = t}) → (Euc 2 ≃ₜ Euc 2))
        (εA : ℝ) (KA : Fin (Nat.card {i : Idx // topIdx i = t}) → Set (Euc 2)),
        0 < εA ∧ εA ≤ 1 / 8 ∧
        (∀ r, ContDiff ℝ ∞ (ΦA r)) ∧ (∀ r, ContDiff ℝ ∞ (ΦA r).symm) ∧
        (∀ r, ΦA r (WithLp.toLp 2 ![0, 0]) = (uNeg (eA r).1).1) ∧
        (∀ r, ΦA r (WithLp.toLp 2 ![1, 0]) = (uPos (eA r).1).1) ∧
        (∀ r, KA r ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ r, Disjoint (KA r) (Z_A t)) ∧
        Pairwise (fun r₁ r₂ => Disjoint (KA r₁) (KA r₂)) ∧
        (∀ r (w : Euc 2), w 0 ∈ Set.Icc (-εA) (1 + εA) → |w 1| ≤ εA → ΦA r w ∈ KA r) := by
    intro t
    have : Finite {i : Idx // topIdx i = t} := (hIA_fin t).to_subtype
    let eA : Fin (Nat.card {i : Idx // topIdx i = t}) ≃ {i : Idx // topIdx i = t} :=
      (Finite.equivFin {i : Idx // topIdx i = t}).symm
    obtain ⟨ΦA, εA, KA, hε0, hεle, hcd, hinv, h0, h1, _, hball, hZ, hpw, hstr⟩ :=
      exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2)
        (Nat.card {i : Idx // topIdx i = t})
        (fun r => (uNeg (eA r).1).1) (fun r => (uPos (eA r).1).1) (hZA_fin t)
        (fun r => ⟨mem_ball_zero_iff.mpr (hNeg_half (eA r).1).1, mem_ball_zero_iff.mpr (hPos_half (eA r).1).1⟩)
        (fun r => ⟨by have h := (hZA_avoid_hit (eA r).1).2; rwa [(eA r).2] at h,
          by have h := (hZA_avoid_hit (eA r).1).1; rwa [(eA r).2] at h⟩)
        (fun r₁ r₂ h => (hEq_of_uHit (eA r₁).1 (eA r₂).1 ((eA r₁).2.trans (eA r₂).2.symm)).2.2 (Subtype.ext h))
        (fun r₁ r₂ hne =>
          ⟨fun h => hne (eA.injective (Subtype.ext ((hEq_of_uHit _ _ ((eA r₁).2.trans (eA r₂).2.symm)).2.1 (Subtype.ext h)))),
           fun h => hne (eA.injective (Subtype.ext ((hEq_of_uHit _ _ ((eA r₁).2.trans (eA r₂).2.symm)).1 (Subtype.ext h))))⟩)
    exact ⟨eA, ΦA, εA, KA, hε0, hεle, hcd, hinv, h0, h1, hball, hZ, hpw, hstr⟩
  choose eA ΦA εA KA hεA0 hεAle hΦA_cd hΦA_inv hΦA_0 hΦA_1 hKA_ball hKA_Z hKA_pw hKA_strip using hRouteA
  -- 6. Local finiteness of `(9/20) * R_W` shells and pairwise-disjoint Voronoi open neighborhoods of the
  -- compact Whitney boundary circles `C_circ i = α_F i ∪ α_G i`.
  let p₀ : Idx → M := fun i => (W.M_B (capBIdx i)).disc.core (vPos i)
  have hShell920_lf : LocallyFinite fun i : Idx =>
      {y : M | dist (r (p₀ i)) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))} :=
    s31c_shell920_lf W hMB_lf capBIdx p₀
      (fun i => (W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩) hIB_fin
  let rBOf (i : Idx) : Fin (Nat.card {j : Idx // capBIdx j = capBIdx i}) :=
    (eB (capBIdx i)).symm ⟨i, rfl⟩
  let rAOf (i : Idx) : Fin (Nat.card {j : Idx // topIdx j = topIdx i}) :=
    (eA (topIdx i)).symm ⟨i, rfl⟩
  have hrB_eq : ∀ i, (eB (capBIdx i) (rBOf i)).1 = i := fun i =>
    congrArg Subtype.val ((eB (capBIdx i)).apply_symm_apply ⟨i, rfl⟩)
  have hrA_eq : ∀ i, (eA (topIdx i) (rAOf i)).1 = i := fun i =>
    congrArg Subtype.val ((eA (topIdx i)).apply_symm_apply ⟨i, rfl⟩)
  have hB_strip_clean_core : ∀ (i : Idx) (k' : Qv.Q.S.κ) (v : ClosedD2) (w : Euc 2),
      w ∈ KB (capBIdx i) (rBOf i) →
      (W.M_B k').disc.core v = discCoreMap4D (W.M_B (capBIdx i)).disc w →
      k' = capBIdx i ∧ v.1 = w := by
    intro i k' v w hw hEq
    have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_ball _ _ hw)
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc wD] at hEq
    have hk_eq : k' = capBIdx i := by
      by_contra hne
      exact Set.disjoint_left.mp (hKB_Z (capBIdx i) (rBOf i)) hw
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨k', hne⟩, ⟨(wD, v), hEq.symm, rfl⟩⟩))
    subst hk_eq
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hKB_Z (capBIdx i) (rBOf i)) hw
      (Or.inl ⟨(wD, v), ⟨fun h => hne (congrArg Subtype.val h.symm), hEq.symm⟩, rfl⟩)
  have hA_strip_clean_core : ∀ (i : Idx) (t' : Extra05TopCapIdx S2_r1) (u : ClosedD2) (w : Euc 2),
      w ∈ KA (topIdx i) (rAOf i) →
      (C0.topCap0 t').disc.core u = discCoreMap4D (C0.topCap0 (topIdx i)).disc w →
      t' = topIdx i ∧ u.1 = w := by
    intro i t' u w hw hEq
    have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_ball _ _ hw)
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (C0.topCap0 (topIdx i)).disc wD] at hEq
    have ht_eq : t' = topIdx i := by
      by_contra hne
      exact Set.disjoint_left.mp (hKA_Z (topIdx i) (rAOf i)) hw
        (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨t', hne⟩, ⟨(wD, u), hEq.symm, rfl⟩⟩)))
    subst ht_eq
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hKA_Z (topIdx i) (rAOf i)) hw
      (Or.inl (Or.inl ⟨(wD, u), ⟨fun h => hne (congrArg Subtype.val h.symm), hEq.symm⟩, rfl⟩))
  have hBA_strip_only : ∀ (i j : Idx) (wB wA : Euc 2),
      wB ∈ KB (capBIdx i) (rBOf i) → wA ∈ KA (topIdx j) (rAOf j) →
      discCoreMap4D (W.M_B (capBIdx i)).disc wB = discCoreMap4D (C0.topCap0 (topIdx j)).disc wA →
      i = j ∧ ((wB = (vPos i).1 ∧ wA = (uPos i).1) ∨ (wB = (vNeg i).1 ∧ wA = (uNeg i).1)) := by
    intro i j wB wA hwB hwA hEq
    have hwB_lt : ‖wB‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_ball _ _ hwB)
    have hwA_lt : ‖wA‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_ball _ _ hwA)
    let wBD : ClosedD2 := ⟨wB, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let wAD : ClosedD2 := ⟨wA, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc wBD,
      discCoreMap4D_eq_core (C0.topCap0 (topIdx j)).disc wAD] at hEq
    obtain ⟨m, hmt, hmk, hcases⟩ := hCoverHits (capBIdx i) (topIdx j) wAD wBD hEq.symm
    have hmi : m = i := by
      let rBm : Fin (Nat.card {a : Idx // capBIdx a = capBIdx i}) := (eB (capBIdx i)).symm ⟨m, hmk⟩
      have hm_in_KB : wB ∈ KB (capBIdx i) rBm := by
        have h0_mem : WithLp.toLp 2 ![(0 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εB (capBIdx i)) (1 + εB (capBIdx i)) ∧ |w 1| ≤ εB (capBIdx i)} :=
          ⟨⟨by change -εB (capBIdx i) ≤ (0 : ℝ); linarith [hεB0 (capBIdx i)],
            by change (0 : ℝ) ≤ 1 + εB (capBIdx i); linarith [hεB0 (capBIdx i)]⟩, by simp [(hεB0 (capBIdx i)).le]⟩
        have h1_mem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εB (capBIdx i)) (1 + εB (capBIdx i)) ∧ |w 1| ≤ εB (capBIdx i)} :=
          ⟨⟨by change -εB (capBIdx i) ≤ (1 : ℝ); linarith [hεB0 (capBIdx i)],
            by change (1 : ℝ) ≤ 1 + εB (capBIdx i); linarith [hεB0 (capBIdx i)]⟩, by simp [(hεB0 (capBIdx i)).le]⟩
        have heq_m : (eB (capBIdx i) rBm).1 = m := congrArg Subtype.val ((eB (capBIdx i)).apply_symm_apply ⟨m, hmk⟩)
        rcases hcases with ⟨_, hv⟩ | ⟨_, hv⟩
        · have hw1 : ΦB (capBIdx i) rBm (WithLp.toLp 2 ![1, 0]) = wB := by
            rw [hΦB_1, heq_m]; exact congrArg Subtype.val hv.symm
          rw [← hw1]; exact hKB_strip (capBIdx i) rBm _ h1_mem.1 h1_mem.2
        · have hw0 : ΦB (capBIdx i) rBm (WithLp.toLp 2 ![0, 0]) = wB := by
            rw [hΦB_0, heq_m]; exact congrArg Subtype.val hv.symm
          rw [← hw0]; exact hKB_strip (capBIdx i) rBm _ h0_mem.1 h0_mem.2
      have hr_eq : rBm = rBOf i := by
        by_contra hne; exact Set.disjoint_left.mp (hKB_pw (capBIdx i) hne) hm_in_KB hwB
      have := congrArg (fun r => (eB (capBIdx i) r).1) hr_eq
      rw [hrB_eq i] at this
      have heq_m : (eB (capBIdx i) rBm).1 = m := congrArg Subtype.val ((eB (capBIdx i)).apply_symm_apply ⟨m, hmk⟩)
      exact heq_m.symm.trans this
    have hmj : m = j := by
      let rAm : Fin (Nat.card {a : Idx // topIdx a = topIdx j}) := (eA (topIdx j)).symm ⟨m, hmt⟩
      have hm_in_KA : wA ∈ KA (topIdx j) rAm := by
        have h0_mem : WithLp.toLp 2 ![(0 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εA (topIdx j)) (1 + εA (topIdx j)) ∧ |w 1| ≤ εA (topIdx j)} :=
          ⟨⟨by change -εA (topIdx j) ≤ (0 : ℝ); linarith [hεA0 (topIdx j)],
            by change (0 : ℝ) ≤ 1 + εA (topIdx j); linarith [hεA0 (topIdx j)]⟩, by simp [(hεA0 (topIdx j)).le]⟩
        have h1_mem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εA (topIdx j)) (1 + εA (topIdx j)) ∧ |w 1| ≤ εA (topIdx j)} :=
          ⟨⟨by change -εA (topIdx j) ≤ (1 : ℝ); linarith [hεA0 (topIdx j)],
            by change (1 : ℝ) ≤ 1 + εA (topIdx j); linarith [hεA0 (topIdx j)]⟩, by simp [(hεA0 (topIdx j)).le]⟩
        have heq_m : (eA (topIdx j) rAm).1 = m := congrArg Subtype.val ((eA (topIdx j)).apply_symm_apply ⟨m, hmt⟩)
        rcases hcases with ⟨hu, _⟩ | ⟨hu, _⟩
        · have hw1 : ΦA (topIdx j) rAm (WithLp.toLp 2 ![1, 0]) = wA := by
            rw [hΦA_1, heq_m]; exact congrArg Subtype.val hu.symm
          rw [← hw1]; exact hKA_strip (topIdx j) rAm _ h1_mem.1 h1_mem.2
        · have hw0 : ΦA (topIdx j) rAm (WithLp.toLp 2 ![0, 0]) = wA := by
            rw [hΦA_0, heq_m]; exact congrArg Subtype.val hu.symm
          rw [← hw0]; exact hKA_strip (topIdx j) rAm _ h0_mem.1 h0_mem.2
      have hr_eq : rAm = rAOf j := by
        by_contra hne; exact Set.disjoint_left.mp (hKA_pw (topIdx j) hne) hm_in_KA hwA
      have := congrArg (fun r => (eA (topIdx j) r).1) hr_eq
      rw [hrA_eq j] at this
      have heq_m : (eA (topIdx j) rAm).1 = m := congrArg Subtype.val ((eA (topIdx j)).apply_symm_apply ⟨m, hmt⟩)
      exact heq_m.symm.trans this
    subst hmi
    refine ⟨hmj, ?_⟩
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨congrArg Subtype.val hv, congrArg Subtype.val hu⟩
    · exact Or.inr ⟨congrArg Subtype.val hv, congrArg Subtype.val hu⟩
  let C_circ (i : Idx) : Set M :=
    (fun s : ℝ => discCoreMap4D (W.M_B (capBIdx i)).disc (ΦB (capBIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]))) '' Set.Icc (-1 : ℝ) 1 ∪
    (fun s : ℝ => discCoreMap4D (C0.topCap0 (topIdx i)).disc (ΦA (topIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]))) '' Set.Icc (-1 : ℝ) 1
  have hC_sub_shell : ∀ i : Idx, C_circ i ⊆
      {y : M | dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))} := by
    intro i y hy
    have hRpos : 0 < extra05_r2WhitRadius η_fill (r (p₀ i)) := (extra05_r2WhitRadius η_fill).pos _
    have hr1_eq := s31c_r1Cap_eq_r2Whit_div12 η_fill (r (p₀ i))
    rcases hy with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hw : ΦB (capBIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KB (capBIdx i) (rBOf i) :=
        hKB_strip _ _ _ ⟨by change -εB (capBIdx i) ≤ (s + 1) / 2; linarith [hs.1, hεB0 (capBIdx i)],
          by change (s + 1) / 2 ≤ 1 + εB (capBIdx i); linarith [hs.2, hεB0 (capBIdx i)]⟩
          (by simp [(hεB0 (capBIdx i)).le])
      have hlt : ‖ΦB (capBIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKB_ball _ _ hw)
      let vD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      dsimp only
      rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc vD]
      have hd := W.validMB.hSmall (capBIdx i) (p₀ i)
        ((W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩)
        ((W.M_B (capBIdx i)).disc.core vD) ((W.M_B (capBIdx i)).disc.range_core_subset ⟨vD, rfl⟩)
      rw [hr1_eq] at hd
      change dist (r (p₀ i)) (r _) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))
      nlinarith only [hd, hRpos]
    · have hw : ΦA (topIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KA (topIdx i) (rAOf i) :=
        hKA_strip _ _ _ ⟨by change -εA (topIdx i) ≤ (s + 1) / 2; linarith [hs.1, hεA0 (topIdx i)],
          by change (s + 1) / 2 ≤ 1 + εA (topIdx i); linarith [hs.2, hεA0 (topIdx i)]⟩
          (by simp [(hεA0 (topIdx i)).le])
      have hlt : ‖ΦA (topIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKA_ball _ _ hw)
      let uD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      dsimp only
      rw [discCoreMap4D_eq_core (C0.topCap0 (topIdx i)).disc uD]
      have hp₀_T : p₀ i ∈ Set.range (C0.topCap0 (topIdx i)).disc.framing := by
        dsimp only [p₀]; rw [← hHitPos i]; exact (C0.topCap0 (topIdx i)).disc.range_core_subset ⟨uPos i, rfl⟩
      have hd := C0.hTop0_small (topIdx i) (p₀ i) hp₀_T
        ((C0.topCap0 (topIdx i)).disc.core uD) ((C0.topCap0 (topIdx i)).disc.range_core_subset ⟨uD, rfl⟩)
      rw [hr1_eq] at hd
      change dist (r (p₀ i)) (r _) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))
      nlinarith only [hd, hRpos]
  have hC_cl : ∀ i : Idx, IsClosed (C_circ i) := fun i => by
    have hB_sm : Continuous (discCoreMap4D (W.M_B (capBIdx i)).disc) :=
      ((W.M_B (capBIdx i)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    have hA_sm : Continuous (discCoreMap4D (C0.topCap0 (topIdx i)).disc) :=
      ((C0.topCap0 (topIdx i)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    have hseg : Continuous (fun s : ℝ => (WithLp.toLp 2 ![(s + 1) / 2, (0 : ℝ)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
        fin_cases j
        · exact (continuous_id.add continuous_const).div_const 2
        · exact continuous_const)
    exact (isCompact_Icc.image (hB_sm.comp ((ΦB (capBIdx i) (rBOf i)).continuous.comp hseg))).isClosed.union
      (isCompact_Icc.image (hA_sm.comp ((ΦA (topIdx i) (rAOf i)).continuous.comp hseg))).isClosed
  have hC_ne : ∀ i : Idx, (C_circ i).Nonempty := fun i =>
    ⟨_, Or.inl ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hC_lf : LocallyFinite C_circ :=
    hShell920_lf.subset fun i y hy => by
      have h1 : dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i)) :=
        hC_sub_shell i hy
      have hpos : 0 < extra05_r2WhitRadius η_fill (r (p₀ i)) := (extra05_r2WhitRadius η_fill).pos _
      change dist (r (p₀ i)) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))
      nlinarith only [h1, hpos]
  have hC_pw : Pairwise fun i j : Idx => Disjoint (C_circ i) (C_circ j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have hmemB : ∀ (a : Idx) (s : ℝ), s ∈ Set.Icc (-1 : ℝ) 1 →
        ΦB (capBIdx a) (rBOf a) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KB (capBIdx a) (rBOf a) := fun a s hs =>
      hKB_strip _ _ _ ⟨by change -εB (capBIdx a) ≤ (s + 1) / 2; linarith [hs.1, hεB0 (capBIdx a)],
        by change (s + 1) / 2 ≤ 1 + εB (capBIdx a); linarith [hs.2, hεB0 (capBIdx a)]⟩
        (by simp [(hεB0 (capBIdx a)).le])
    have hmemA : ∀ (a : Idx) (s : ℝ), s ∈ Set.Icc (-1 : ℝ) 1 →
        ΦA (topIdx a) (rAOf a) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KA (topIdx a) (rAOf a) := fun a s hs =>
      hKA_strip _ _ _ ⟨by change -εA (topIdx a) ≤ (s + 1) / 2; linarith [hs.1, hεA0 (topIdx a)],
        by change (s + 1) / 2 ≤ 1 + εA (topIdx a); linarith [hs.2, hεA0 (topIdx a)]⟩
        (by simp [(hεA0 (topIdx a)).le])
    rcases hyi with ⟨s₁, hs₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩ <;> rcases hyj with ⟨s₂, hs₂, hEq⟩ | ⟨s₂, hs₂, hEq⟩
    · have hw1 := hmemB i s₁ hs₁
      have hw2 := hmemB j s₂ hs₂
      have hw2_lt : ‖ΦB (capBIdx j) (rBOf j) (WithLp.toLp 2 ![(s₂ + 1) / 2, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKB_ball _ _ hw2)
      let v2 : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      dsimp only at hEq
      rw [discCoreMap4D_eq_core (W.M_B (capBIdx j)).disc v2] at hEq
      obtain ⟨hk_eq, hv_eq⟩ := hB_strip_clean_core i (capBIdx j) v2 _ hw1 hEq
      have hr_ne : rBOf i ≠ (eB (capBIdx i)).symm ⟨j, hk_eq⟩ := fun h => by
        have := congrArg (fun r => (eB (capBIdx i) r).1) h
        rw [hrB_eq i] at this
        have h2 : (eB (capBIdx i) ((eB (capBIdx i)).symm ⟨j, hk_eq⟩)).1 = j :=
          congrArg Subtype.val ((eB (capBIdx i)).apply_symm_apply ⟨j, hk_eq⟩)
        exact hij (this.trans h2)
      have htransB : ∀ (k₁ k₂ : Qv.Q.S.κ) (h : k₂ = k₁) (r₂ : {a : Idx // capBIdx a = k₂}),
          KB k₂ ((eB k₂).symm r₂) = KB k₁ ((eB k₁).symm ⟨r₂.1, r₂.2.trans h⟩) := by
        rintro k₁ _ rfl ⟨a, rfl⟩; rfl
      have hw2' : v2.1 ∈ KB (capBIdx i) ((eB (capBIdx i)).symm ⟨j, hk_eq⟩) := by
        rw [← htransB (capBIdx i) (capBIdx j) hk_eq ⟨j, rfl⟩]; exact hw2
      rw [hv_eq] at hw2'
      exact Set.disjoint_left.mp (hKB_pw (capBIdx i) hr_ne) hw1 hw2'
    · exact hij (hBA_strip_only i j _ _ (hmemB i s₁ hs₁) (hmemA j s₂ hs₂) hEq.symm).1
    · exact hij (hBA_strip_only j i _ _ (hmemB j s₂ hs₂) (hmemA i s₁ hs₁) hEq).1.symm
    · have hw1 := hmemA i s₁ hs₁
      have hw2 := hmemA j s₂ hs₂
      have hw2_lt : ‖ΦA (topIdx j) (rAOf j) (WithLp.toLp 2 ![(s₂ + 1) / 2, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKA_ball _ _ hw2)
      let u2 : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      dsimp only at hEq
      rw [discCoreMap4D_eq_core (C0.topCap0 (topIdx j)).disc u2] at hEq
      obtain ⟨ht_eq, hu_eq⟩ := hA_strip_clean_core i (topIdx j) u2 _ hw1 hEq
      have hr_ne : rAOf i ≠ (eA (topIdx i)).symm ⟨j, ht_eq⟩ := fun h => by
        have := congrArg (fun r => (eA (topIdx i) r).1) h
        rw [hrA_eq i] at this
        have h2 : (eA (topIdx i) ((eA (topIdx i)).symm ⟨j, ht_eq⟩)).1 = j :=
          congrArg Subtype.val ((eA (topIdx i)).apply_symm_apply ⟨j, ht_eq⟩)
        exact hij (this.trans h2)
      have htransA : ∀ (t₁ t₂ : Extra05TopCapIdx S2_r1) (h : t₂ = t₁) (r₂ : {a : Idx // topIdx a = t₂}),
          KA t₂ ((eA t₂).symm r₂) = KA t₁ ((eA t₁).symm ⟨r₂.1, r₂.2.trans h⟩) := by
        rintro t₁ _ rfl ⟨a, rfl⟩; rfl
      have hw2' : u2.1 ∈ KA (topIdx i) ((eA (topIdx i)).symm ⟨j, ht_eq⟩) := by
        rw [← htransA (topIdx i) (topIdx j) ht_eq ⟨j, rfl⟩]; exact hw2
      rw [hu_eq] at hw2'
      exact Set.disjoint_left.mp (hKA_pw (topIdx i) hr_ne) hw1 hw2'
  obtain ⟨U_vor, hUvor_open, hUvor_cov, hUvor_pw⟩ :=
    s31c_exists_pairwise_disjoint_open_nbhd hC_cl hC_ne hC_lf hC_pw
  -- 7. Invoke `s31c_single_collar_and_raw_fill` for each `i : Idx`!
  have hObs_cl : IsClosed (v0Stage4Obs Qv ∪ s32cFullObstacle Qv hLift S1 S2_r1) :=
    (v0Stage4Obs_isClosed Qv hLift).union (s32c_fullObstacle_isClosed Qv hLift S1 S2_r1)
  have hBuild : ∀ i : Idx,
      ∃ (φ_F φ_G : Euc 2 ≃ₜ Euc 2) (ρ_c : ℝ) (Φ_col : Euc4 → M) (f_raw : Euc 2 → M),
        0 < ρ_c ∧ ρ_c < min (εB (capBIdx i)) (εA (topIdx i)) / 2 ∧
        ContDiff ℝ ∞ φ_F ∧ ContDiff ℝ ∞ φ_F.symm ∧
        ContDiff ℝ ∞ φ_G ∧ ContDiff ℝ ∞ φ_G.symm ∧
        φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
        φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1 ∧
        (∀ s t : ℝ, |s| ≤ 1 + min (εB (capBIdx i)) (εA (topIdx i)) →
          |t| ≤ min (εB (capBIdx i)) (εA (topIdx i)) →
          φ_F (WithLp.toLp 2 ![s, t]) ∈ KB (capBIdx i) (rBOf i)) ∧
        (∀ t s : ℝ, |s| ≤ 1 + min (εB (capBIdx i)) (εA (topIdx i)) →
          |t| ≤ min (εB (capBIdx i)) (εA (topIdx i)) →
          φ_G (WithLp.toLp 2 ![t, s]) ∈ KA (topIdx i) (rAOf i)) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
        Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
        (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
        Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆
          ({y : M | dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))} ∩
            (v0Stage4Obs Qv ∪ s32cFullObstacle Qv hLift S1 S2_r1)ᶜ ∩ U_vor i) ∧
        (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
          Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
            discCoreMap4D (W.M_B (capBIdx i)).disc (φ_F (WithLp.toLp 2 ![s, t]))) ∧
        (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
          Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
            discCoreMap4D (C0.topCap0 (topIdx i)).disc (φ_G (WithLp.toLp 2 ![t, s]))) ∧
        ContinuousOn f_raw parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        f_raw '' parabLens2D ⊆
          ({y : M | dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))} ∩
            (v0Stage4Obs Qv)ᶜ) := by
    intro i
    let δ₀ : ℝ := min (εB (capBIdx i)) (εA (topIdx i))
    have hδ₀0 : 0 < δ₀ := lt_min (hεB0 (capBIdx i)) (hεA0 (topIdx i))
    have hδ₀_lt : δ₀ < 1 / 4 := (min_le_left _ _).trans_lt ((hεBle (capBIdx i)).trans_lt (by norm_num))
    let Shell10 : Set M :=
      {y : M | dist (r (p₀ i)) (r y) < (1 / 10 : ℝ) * extra05_r2WhitRadius η_fill (r (p₀ i))}
    have hShell10_open : IsOpen Shell10 :=
      isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
    let U_col : Set M := Shell10 ∩ (v0Stage4Obs Qv ∪ s32cFullObstacle Qv hLift S1 S2_r1)ᶜ ∩ U_vor i
    let U_fill : Set M := Shell10 ∩ (v0Stage4Obs Qv)ᶜ
    have hUcol_open : IsOpen U_col := (hShell10_open.inter hObs_cl.isOpen_compl).inter (hUvor_open i)
    obtain ⟨D_seg, hDseg_bdy, hDseg_disj, hDseg_sm⟩ :=
      (C0.hTop0_pair (capBIdx i) (topIdx i)).fill i.2.2.1
    have hRpos : 0 < extra05_r2WhitRadius η_fill (r (p₀ i)) := (extra05_r2WhitRadius η_fill).pos _
    have hr1_eq := s31c_r1Cap_eq_r2Whit_div12 η_fill (r (p₀ i))
    have hDseg_fill : Set.range D_seg ⊆ U_fill := by
      rintro y ⟨w, rfl⟩
      refine ⟨?_, Set.disjoint_left.mp hDseg_disj ⟨w, rfl⟩⟩
      let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩
      have hp0_mem : p₀ i ∈ Set.range D_seg := by
        refine ⟨boundaryS1ToD2 z0, ?_⟩
        rw [hDseg_bdy z0]
        change (if (0 : ℝ) ≤ (z0.1 : Euc 2) 1 then
          (C0.topCap0 (topIdx i)).disc.core (closedD2Seg (uPos i) (uNeg i) ((1 - (z0.1 : Euc 2) 0) / 2) _ _)
          else _) = p₀ i
        have hz0_0 : (z0.1 : Euc 2) 0 = 1 := rfl
        have hz0_1 : (z0.1 : Euc 2) 1 = 0 := rfl
        rw [ite_eq_left (by rw [hz0_1])]
        have hseg0 : ∀ h0 h1, closedD2Seg (uPos i) (uNeg i) ((1 - (z0.1 : Euc 2) 0) / 2) h0 h1 = uPos i :=
          fun h0 h1 => Subtype.ext (by
            change (1 - (1 - (z0.1 : Euc 2) 0) / 2) • (uPos i).1 + ((1 - (z0.1 : Euc 2) 0) / 2) • (uNeg i).1 = (uPos i).1
            rw [hz0_0]; norm_num)
        rw [hseg0]; exact hHitPos i
      have hd := hDseg_sm (p₀ i) hp0_mem (D_seg w) ⟨w, rfl⟩
      rw [hr1_eq] at hd; change dist (r (p₀ i)) (r (D_seg w)) < _; linarith
    have hB_half_fill : ∀ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 → (W.M_B (capBIdx i)).disc.core v ∈ U_fill := by
      intro v hv
      refine ⟨?_, fun hmem => s31c_MB_inner_clear_obs W (capBIdx i) v hv (Or.inl hmem)⟩
      have hd := W.validMB.hSmall (capBIdx i) (p₀ i)
        ((W.M_B (capBIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩)
        ((W.M_B (capBIdx i)).disc.core v) ((W.M_B (capBIdx i)).disc.range_core_subset ⟨v, rfl⟩)
      rw [hr1_eq] at hd; change dist (r (p₀ i)) (r _) < _; linarith
    have hA_half_fill : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → (C0.topCap0 (topIdx i)).disc.core u ∈ U_fill := by
      intro u hu
      refine ⟨?_, fun hmem => s31c_topCap0_inner_clear_obs C0 (topIdx i) u hu (Or.inl hmem)⟩
      have hp₀_T : p₀ i ∈ Set.range (C0.topCap0 (topIdx i)).disc.framing := by
        dsimp only [p₀]; rw [← hHitPos i]; exact (C0.topCap0 (topIdx i)).disc.range_core_subset ⟨uPos i, rfl⟩
      have hd := C0.hTop0_small (topIdx i) (p₀ i) hp₀_T
        ((C0.topCap0 (topIdx i)).disc.core u) ((C0.topCap0 (topIdx i)).disc.range_core_subset ⟨u, rfl⟩)
      rw [hr1_eq] at hd; change dist (r (p₀ i)) (r _) < _; linarith
    exact s31c_single_collar_and_raw_fill P.orient (W.M_B (capBIdx i)) (C0.topCap0 (topIdx i))
      (hPos_half i).2 (hNeg_half i).2 (hPos_half i).1 (hNeg_half i).1
      (hHitPos i).symm (hHitNeg i).symm (hSignPos i) (hSignNeg i)
      (ΦB (capBIdx i) (rBOf i)) (ΦA (topIdx i) (rAOf i))
      (hΦB_cd _ _) (hΦB_inv _ _) (hΦA_cd _ _) (hΦA_inv _ _)
      (by rw [hΦB_0, hrB_eq i]) (by rw [hΦB_1, hrB_eq i])
      (by rw [hΦA_0, hrA_eq i]) (by rw [hΦA_1, hrA_eq i])
      hδ₀0 hδ₀_lt (hKB_ball _ _) (hKA_ball _ _)
      (fun w hw0 hw1 => hKB_strip _ _ w
        ⟨by linarith [hw0.1, min_le_left (εB (capBIdx i)) (εA (topIdx i))],
         hw0.2.trans (by linarith [min_le_left (εB (capBIdx i)) (εA (topIdx i))])⟩
        (hw1.trans (min_le_left _ _)))
      (fun w hw0 hw1 => hKA_strip _ _ w
        ⟨by linarith [hw0.1, min_le_right (εB (capBIdx i)) (εA (topIdx i))],
         hw0.2.trans (by linarith [min_le_right (εB (capBIdx i)) (εA (topIdx i))])⟩
        (hw1.trans (min_le_right _ _)))
      (fun w₁ hw₁ w₂ hw₂ hEq => by
        have hw1_lt : ‖w₁‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_ball _ _ hw₁)
        let w1D : ClosedD2 := ⟨w₁, mem_closedBall_zero_iff.mpr (by linarith)⟩
        rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc w1D] at hEq
        exact (hB_strip_clean_core i (capBIdx i) w1D w₂ hw₂ hEq).2)
      (fun w₁ hw₁ w₂ hw₂ hEq => by
        have hw1_lt : ‖w₁‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_ball _ _ hw₁)
        let w1D : ClosedD2 := ⟨w₁, mem_closedBall_zero_iff.mpr (by linarith)⟩
        rw [discCoreMap4D_eq_core (C0.topCap0 (topIdx i)).disc w1D] at hEq
        exact (hA_strip_clean_core i (topIdx i) w1D w₂ hw₂ hEq).2)
      (fun wB hwB wA hwA hEq => (hBA_strip_only i i wB wA hwB hwA hEq).2)
      hUcol_open
      (fun s hs => by
        have hmem : discCoreMap4D (W.M_B (capBIdx i)).disc (ΦB (capBIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])) ∈ C_circ i :=
          Or.inl ⟨s, hs, rfl⟩
        have hw : ΦB (capBIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KB (capBIdx i) (rBOf i) :=
          hKB_strip _ _ _ ⟨by change -εB (capBIdx i) ≤ (s + 1) / 2; linarith [hs.1, hεB0 (capBIdx i)],
            by change (s + 1) / 2 ≤ 1 + εB (capBIdx i); linarith [hs.2, hεB0 (capBIdx i)]⟩
            (by simp [(hεB0 (capBIdx i)).le])
        have hlt : ‖ΦB (capBIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
          mem_ball_zero_iff.mp (hKB_ball _ _ hw)
        let vD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
        refine ⟨⟨hC_sub_shell i hmem, ?_⟩, hUvor_cov i hmem⟩
        rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc vD]
        rintro (h0 | (hS1 | hWh))
        · exact s31c_MB_inner_clear_obs W (capBIdx i) vD hlt (Or.inl h0)
        · exact s31c_MB_inner_clear_obs W (capBIdx i) vD hlt (Or.inr hS1)
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          exact Set.disjoint_left.mp (W.validMB.hWhitneyCore (capBIdx i) l) ⟨vD, rfl⟩ hl)
      (fun s hs => by
        have hmem : discCoreMap4D (C0.topCap0 (topIdx i)).disc (ΦA (topIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])) ∈ C_circ i :=
          Or.inr ⟨s, hs, rfl⟩
        have hw : ΦA (topIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KA (topIdx i) (rAOf i) :=
          hKA_strip _ _ _ ⟨by change -εA (topIdx i) ≤ (s + 1) / 2; linarith [hs.1, hεA0 (topIdx i)],
            by change (s + 1) / 2 ≤ 1 + εA (topIdx i); linarith [hs.2, hεA0 (topIdx i)]⟩
            (by simp [(hεA0 (topIdx i)).le])
        have hlt : ‖ΦA (topIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
          mem_ball_zero_iff.mp (hKA_ball _ _ hw)
        let uD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
        refine ⟨⟨hC_sub_shell i hmem, ?_⟩, hUvor_cov i hmem⟩
        rw [discCoreMap4D_eq_core (C0.topCap0 (topIdx i)).disc uD]
        rintro (h0 | (hS1 | hWh))
        · exact s31c_topCap0_inner_clear_obs C0 (topIdx i) uD hlt (Or.inl h0)
        · exact s31c_topCap0_inner_clear_obs C0 (topIdx i) uD hlt (Or.inr hS1)
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          exact Set.disjoint_left.mp (hKA_Z (topIdx i) (rAOf i)) hw
            (Or.inr (Set.mem_iUnion.mpr ⟨l, ⟨uD, ⟨hlt, hl⟩, rfl⟩⟩)))
      hB_half_fill hA_half_fill D_seg hDseg_bdy hDseg_fill
  choose φ_F φ_G ρ_c Φ_col f_raw hρc0 hρc_lt hφF_cd hφF_inv hφG_cd hφG_inv
    hφF_pos hφF_neg hφG_pos hφG_neg hStripF hStripG hΦ_sm hΦ_inj hΦ_bij hΦ_U
    hΦ_F hΦ_G hf_cont hf_bdry hf_U using hBuild
  let δ_strip : Idx → ℝ := fun i => ρ_c i / 8
  have hδs0 : ∀ i, 0 < δ_strip i := fun i => by dsimp only [δ_strip]; linarith [hρc0 i]
  have hδs_lt : ∀ i, δ_strip i < ρ_c i / 4 := fun i => by dsimp only [δ_strip]; linarith [hρc0 i]
  have hδs_le_min : ∀ i, δ_strip i ≤ min (εB (capBIdx i)) (εA (topIdx i)) := fun i => by
    dsimp only [δ_strip]; linarith [hρc_lt i, hρc0 i]
  have hρc1 : ∀ i, ρ_c i < 1 / 4 := fun i =>
    (hρc_lt i).trans (by linarith [min_le_left (εB (capBIdx i)) (εA (topIdx i)), hεBle (capBIdx i)])
  -- 8. Package into `S31CStageBRawCollars`!
  refine ⟨{
    Idx := Idx
    hIdx_countable := hIdx_cnt
    topIdx := topIdx
    capBIdx := capBIdx
    uPos := uPos
    uNeg := uNeg
    vPos := vPos
    vNeg := vNeg
    hHitPos := hHitPos
    hHitNeg := hHitNeg
    hPos_half := hPos_half
    hNeg_half := hNeg_half
    hSignPos := hSignPos
    hSignNeg := hSignNeg
    hOppSign := hOppSign
    hCoverHits := hCoverHits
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
    δ_strip := δ_strip
    hδs0 := hδs0
    hδs_lt := hδs_lt
    hφF_pts := fun i => ⟨hφF_pos i, hφF_neg i⟩
    hφG_pts := fun i => ⟨hφG_pos i, hφG_neg i⟩
    hφF_ball := fun i => by
      rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
      have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
      rw [hEq]
      exact hKB_ball _ _ (hStripF i (p 0) (p 1) (hp0.trans (by linarith [hδs_le_min i]))
        (hp1.trans (hδs_le_min i)))
    hφG_ball := fun i => by
      rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
      have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
      rw [hEq]
      exact hKA_ball _ _ (hStripG i (p 0) (p 1) (hp1.trans (by linarith [hδs_le_min i]))
        (hp0.trans (hδs_le_min i)))
    hΦ_sheetF := fun i s t hs ht =>
      hΦ_F i s t (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))
    hΦ_sheetG := fun i t s hs ht =>
      hΦ_G i t s (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))
    hF_strip_clean := fun i k v s t hs ht hEq => by
      rw [hΦ_F i s t (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))] at hEq
      exact hB_strip_clean_core i k v _
        (hStripF i s t (hs.trans (by linarith [hδs_le_min i])) (ht.trans (hδs_le_min i))) hEq
    hG_strip_clean_global := fun i t u t' s hs ht hEq => by
      rw [hΦ_G i t' s (hs.trans (by linarith [hδs_lt i])) (ht.trans_lt (hδs_lt i))] at hEq
      exact hA_strip_clean_core i t u _
        (hStripG i t' s (hs.trans (by linarith [hδs_le_min i])) (ht.trans (hδs_le_min i))) hEq
    hG_arc_off_B := fun i k v s hs hEq => by
      rw [hΦ_G i 0 s (by linarith [hρc0 i]) (by simp [hρc0 i])] at hEq
      have hwA := hStripG i 0 s (by linarith [hs, lt_min (hεB0 (capBIdx i)) (hεA0 (topIdx i))])
        (by simp [le_min (hεB0 (capBIdx i)).le (hεA0 (topIdx i)).le])
      have hwA_lt : ‖φ_G i (WithLp.toLp 2 ![0, s])‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_ball _ _ hwA)
      let uD : ClosedD2 := ⟨φ_G i (WithLp.toLp 2 ![0, s]), mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core (C0.topCap0 (topIdx i)).disc uD] at hEq
      obtain ⟨j, hjt, _, hcases⟩ := hCoverHits k (topIdx i) uD v hEq.symm
      let rAj : Fin (Nat.card {a : Idx // topIdx a = topIdx i}) := (eA (topIdx i)).symm ⟨j, hjt⟩
      have heq_j : (eA (topIdx i) rAj).1 = j := congrArg Subtype.val ((eA (topIdx i)).apply_symm_apply ⟨j, hjt⟩)
      have hu_in_KAj : uD.1 ∈ KA (topIdx i) rAj := by
        have h0_mem : WithLp.toLp 2 ![(0 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εA (topIdx i)) (1 + εA (topIdx i)) ∧ |w 1| ≤ εA (topIdx i)} :=
          ⟨⟨by change -εA (topIdx i) ≤ (0 : ℝ); linarith [hεA0 (topIdx i)],
            by change (0 : ℝ) ≤ 1 + εA (topIdx i); linarith [hεA0 (topIdx i)]⟩, by simp [(hεA0 (topIdx i)).le]⟩
        have h1_mem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εA (topIdx i)) (1 + εA (topIdx i)) ∧ |w 1| ≤ εA (topIdx i)} :=
          ⟨⟨by change -εA (topIdx i) ≤ (1 : ℝ); linarith [hεA0 (topIdx i)],
            by change (1 : ℝ) ≤ 1 + εA (topIdx i); linarith [hεA0 (topIdx i)]⟩, by simp [(hεA0 (topIdx i)).le]⟩
        rcases hcases with ⟨hu, _⟩ | ⟨hu, _⟩
        · have hw1 : ΦA (topIdx i) rAj (WithLp.toLp 2 ![1, 0]) = uD.1 := by
            rw [hΦA_1, heq_j]; exact congrArg Subtype.val hu.symm
          rw [← hw1]; exact hKA_strip (topIdx i) rAj _ h1_mem.1 h1_mem.2
        · have hw0 : ΦA (topIdx i) rAj (WithLp.toLp 2 ![0, 0]) = uD.1 := by
            rw [hΦA_0, heq_j]; exact congrArg Subtype.val hu.symm
          rw [← hw0]; exact hKA_strip (topIdx i) rAj _ h0_mem.1 h0_mem.2
      have hr_eq : rAj = rAOf i := by
        by_contra hne; exact Set.disjoint_left.mp (hKA_pw (topIdx i) hne) hu_in_KAj hwA
      have hji : j = i := by
        have := congrArg (fun r => (eA (topIdx i) r).1) hr_eq
        rw [hrA_eq i, heq_j] at this; exact this
      subst hji
      rcases hcases with ⟨hu, _⟩ | ⟨hu, _⟩
      · have h1 : φ_G j (WithLp.toLp 2 ![0, s]) = φ_G j (WithLp.toLp 2 ![0, 1]) := by
          rw [hφG_pos j]; exact congrArg Subtype.val hu
        have hs1 : s = 1 := by simpa using congrArg (fun p : Euc 2 => p 1) ((φ_G j).injective h1)
        rw [hs1] at hs; norm_num at hs
      · have h1 : φ_G j (WithLp.toLp 2 ![0, s]) = φ_G j (WithLp.toLp 2 ![0, -1]) := by
          rw [hφG_neg j]; exact congrArg Subtype.val hu
        have hs1 : s = -1 := by simpa using congrArg (fun p : Euc 2 => p 1) ((φ_G j).injective h1)
        rw [hs1] at hs; norm_num at hs
    hF_arc_off_T := fun i t u s hs hEq => by
      rw [hΦ_F i s 0 (by linarith [hρc0 i]) (by simp [hρc0 i])] at hEq
      have hwB := hStripF i s 0 (by linarith [hs, lt_min (hεB0 (capBIdx i)) (hεA0 (topIdx i))])
        (by simp [le_min (hεB0 (capBIdx i)).le (hεA0 (topIdx i)).le])
      have hwB_lt : ‖φ_F i (WithLp.toLp 2 ![s, 0])‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_ball _ _ hwB)
      let vD : ClosedD2 := ⟨φ_F i (WithLp.toLp 2 ![s, 0]), mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core (W.M_B (capBIdx i)).disc vD] at hEq
      obtain ⟨j, _, hjk, hcases⟩ := hCoverHits (capBIdx i) t u vD hEq
      let rBj : Fin (Nat.card {a : Idx // capBIdx a = capBIdx i}) := (eB (capBIdx i)).symm ⟨j, hjk⟩
      have heq_j : (eB (capBIdx i) rBj).1 = j := congrArg Subtype.val ((eB (capBIdx i)).apply_symm_apply ⟨j, hjk⟩)
      have hv_in_KBj : vD.1 ∈ KB (capBIdx i) rBj := by
        have h0_mem : WithLp.toLp 2 ![(0 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εB (capBIdx i)) (1 + εB (capBIdx i)) ∧ |w 1| ≤ εB (capBIdx i)} :=
          ⟨⟨by change -εB (capBIdx i) ≤ (0 : ℝ); linarith [hεB0 (capBIdx i)],
            by change (0 : ℝ) ≤ 1 + εB (capBIdx i); linarith [hεB0 (capBIdx i)]⟩, by simp [(hεB0 (capBIdx i)).le]⟩
        have h1_mem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {w : Euc 2 | w 0 ∈ Set.Icc (-εB (capBIdx i)) (1 + εB (capBIdx i)) ∧ |w 1| ≤ εB (capBIdx i)} :=
          ⟨⟨by change -εB (capBIdx i) ≤ (1 : ℝ); linarith [hεB0 (capBIdx i)],
            by change (1 : ℝ) ≤ 1 + εB (capBIdx i); linarith [hεB0 (capBIdx i)]⟩, by simp [(hεB0 (capBIdx i)).le]⟩
        rcases hcases with ⟨_, hv⟩ | ⟨_, hv⟩
        · have hw1 : ΦB (capBIdx i) rBj (WithLp.toLp 2 ![1, 0]) = vD.1 := by
            rw [hΦB_1, heq_j]; exact congrArg Subtype.val hv.symm
          rw [← hw1]; exact hKB_strip (capBIdx i) rBj _ h1_mem.1 h1_mem.2
        · have hw0 : ΦB (capBIdx i) rBj (WithLp.toLp 2 ![0, 0]) = vD.1 := by
            rw [hΦB_0, heq_j]; exact congrArg Subtype.val hv.symm
          rw [← hw0]; exact hKB_strip (capBIdx i) rBj _ h0_mem.1 h0_mem.2
      have hr_eq : rBj = rBOf i := by
        by_contra hne; exact Set.disjoint_left.mp (hKB_pw (capBIdx i) hne) hv_in_KBj hwB
      have hji : j = i := by
        have := congrArg (fun r => (eB (capBIdx i) r).1) hr_eq
        rw [hrB_eq i, heq_j] at this; exact this
      subst hji
      rcases hcases with ⟨_, hv⟩ | ⟨_, hv⟩
      · have h1 : φ_F j (WithLp.toLp 2 ![s, 0]) = φ_F j (WithLp.toLp 2 ![1, 0]) := by
          rw [hφF_pos j]; exact congrArg Subtype.val hv
        have hs1 : s = 1 := by simpa using congrArg (fun p : Euc 2 => p 0) ((φ_F j).injective h1)
        rw [hs1] at hs; norm_num at hs
      · have h1 : φ_F j (WithLp.toLp 2 ![s, 0]) = φ_F j (WithLp.toLp 2 ![-1, 0]) := by
          rw [hφF_neg j]; exact congrArg Subtype.val hv
        have hs1 : s = -1 := by simpa using congrArg (fun p : Euc 2 => p 0) ((φ_F j).injective h1)
        rw [hs1] at hs; norm_num at hs
    hCol_bdry_pw := fun i j hij =>
      (hUvor_pw hij).mono ((hΦ_U i).trans Set.inter_subset_right) ((hΦ_U j).trans Set.inter_subset_right)
    hCol_disj_v0Obs := fun i =>
      Set.disjoint_left.mpr fun y hy hObs => ((hΦ_U i hy).1.2) (Or.inl hObs)
    hCol_disj_stage1Obs := fun i =>
      Set.disjoint_left.mpr fun y hy hObs => ((hΦ_U i hy).1.2) (Or.inr (Or.inl hObs))
    hCol_disj_fullObs := fun i =>
      Set.disjoint_left.mpr fun y hy hObs => ((hΦ_U i hy).1.2) (Or.inr hObs)
    hCol_shell := fun i y hy => (hΦ_U i hy).1.1
    hShell920_lf := hShell920_lf
    f_raw := f_raw
    hf_raw_cont := hf_cont
    hf_raw_bdry := hf_bdry
    hf_raw_disj_v0Obs := fun i =>
      Set.disjoint_left.mpr fun y hy hObs => (hf_U i hy).2 hObs
    hf_raw_shell := fun i p hp => (hf_U i ⟨p, hp, rfl⟩).1
  }⟩

/-- **Combined Stage 0 + Step B Builder Directly from `V0Round1WitnessV2`**:
runs `sub32_stage0_clean_topCap_family` (`Sub32V2_01B2`) followed by `s31c_stageB_collar_and_raw_fill`. -/
theorem s31c_stage0_and_stageB_of_witness
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) :
    ∃ C0 : Sub32Stage0CleanCaps (extra05_r1CapRadius η_fill)
        (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 W,
      Nonempty (S31CStageBRawCollars η_fill Qv hLift S1 S2_r1 W C0) := by
  obtain ⟨C0⟩ := sub32_stage0_clean_topCap_family Qv hLift S1 S2_r1 W
  exact ⟨C0, s31c_stageB_collar_and_raw_fill Qv hLift S1 S2_r1 W C0⟩

end StageBGlobal

#print axioms s31cParabLensToClosedD2_continuousOn
#print axioms s31cParabLensToClosedD2_bdry
#print axioms s31c_bdry_fill_to_lens
#print axioms s31c_exists_pairwise_disjoint_open_nbhd
#print axioms s31c_MB_inner_clear_obs
#print axioms s31c_topCap0_inner_clear_obs
#print axioms s31c_shell920_lf
#print axioms s31c_stageB_collar_and_raw_fill
#print axioms s31c_stage0_and_stageB_of_witness

end Poincare4DModern.Core
