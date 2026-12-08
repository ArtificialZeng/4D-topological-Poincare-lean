import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02B_InnerHalfBBElim4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FactoryCriterion4D

/-! The closed Whitney lenses of the slab-protected move can cover an inner
contact with the swept outer slab only if their boundary also meets the slab.
For genuine cap coincidences one can use the stationary sheet of the Whitney
move instead. This version of the simultaneous move uses the actual open and
core obstacles and leaves the outer framing fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CleanBBWhitneyElim

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The slab-protected Whitney package already requires every original
strict-inner B core to miss the whole swept outer slab. -/
theorem cdxAstra25_whitney_requires_initial_slab_clearance
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (D : Sub25BInjCleanBBWhitneyData sep) (x : Sub25BInjParBIdx S1 sep.hG_eq)
    (u : ClosedD2) (hu : ‖u.1‖ < 1/2) :
    (sub25BInjCapB sep x).disc.core u ∉ sub25BInjOuterBSlabUnion Qv := by
  intro hit
  obtain ⟨i,p,⟨hp0,hp1⟩,hpu⟩ := D.hCover_inner_outer x u hu hit
  let q : Euc 2 := WithLp.toLp 2 ![p 1, 1 - (p 1)^2]
  have hq0 : q 0 = p 1 := rfl
  have hq1 : q 1 = 1 - (p 1)^2 := rfl
  have hs : (p 1)^2 ≤ 1 := by nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
  have hq : q ∈ parabLens2D := ⟨by simpa only [hq0] using hp1, by rw [hq0,hq1]; linarith,
    by rw [hq0,hq1]⟩
  let W := D.W x i
  have hb : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) ∈
      Metric.thickening W.r_top parabLensBdry4D :=
    Metric.self_subset_thickening W.hrtop_pos _ ⟨rfl,rfl,hp1, Or.inr rfl⟩
  have he : (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) =
      parabSheetG (WithLp.toLp 2 ![0,p 1]) := by
    ext k; fin_cases k <;> simp [parabSheetG,q]
  have hmodel : W.wCore q = D.Φ_col x i (parabSheetG (WithLp.toLp 2 ![0,p 1])) := by
    rw [FramedWhitneyDiscOnCollar4D.wCore, W.eq_topTwist_near_bdry _ hb, he,
      topTwistDiffeo_fixes_parabSheetG]
  have hp : (WithLp.toLp 2 ![(0 : ℝ),p 1] : Euc 2) = p := by
    ext k; fin_cases k
    · exact hp0.symm
    · rfl
  have hmatch := D.hMatch_G x i 0 (p 1)
    (hp1.trans (by linarith [D.hδs0 x i])) (by simp [(D.hδs0 x i).le])
  rw [hp,hpu,v6attack_discCoreMap4D_eq_core] at hmatch
  rw [hp] at hmodel
  exact Set.disjoint_left.mp (D.hW_clear_obs x i) ⟨q,hq,hmodel.trans hmatch⟩ (Or.inr hit)

/-- Framed Whitney lenses with moving arcs on the strict inner halves. A
stationary arc may lie on a frozen outer cap. Only actual distinct B
preimages with the same image must be covered. -/
structure CdxAstra25RelativeWhitneyData
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) where
  n : Sub25BInjParBIdx S1 sep.hG_eq → ℕ
  K_fill : Set M
  δ_W : ∀ x, Fin (n x) → ControlRadius
  ρ_c : ∀ x, Fin (n x) → ℝ
  δ_s : ∀ x, Fin (n x) → ℝ
  r_F : ∀ x, Fin (n x) → ℝ
  hδs0 : ∀ x i, 0 < δ_s x i
  hρc0 : ∀ x i, 0 < ρ_c x i
  hρc1 : ∀ x i, ρ_c x i < 1 / 4
  hδs_le : ∀ x i, δ_s x i ≤ ρ_c x i / 8
  hrF0 : ∀ x i, 0 < r_F x i
  hrF_le : ∀ x i, r_F x i ≤ ρ_c x i / 8
  φ_A : ∀ x, Fin (n x) → (Euc 2 ≃ₜ Euc 2)
  hφA_cd : ∀ x i, ContDiff ℝ ∞ (φ_A x i)
  hφA_inv : ∀ x i, ContDiff ℝ ∞ (φ_A x i).symm
  hφA_ball : ∀ x i,
    φ_A x i '' {p : Euc 2 | |p 0| ≤ δ_s x i ∧ |p 1| ≤ 1 + δ_s x i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hStrip_pw : ∀ x, Pairwise fun i j : Fin (n x) =>
    Disjoint (φ_A x i '' {p : Euc 2 | |p 0| ≤ δ_s x i ∧ |p 1| ≤ 1 + δ_s x i})
      (φ_A x j '' {p : Euc 2 | |p 0| ≤ δ_s x j ∧ |p 1| ≤ 1 + δ_s x j})
  Φ_col : ∀ x, Fin (n x) → Euc4 → M
  hΦ_sm : ∀ x i,
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col x i) (Metric.thickening (ρ_c x i) parabLensBdry4D)
  hΦ_inj : ∀ x i, Set.InjOn (Φ_col x i) (Metric.thickening (ρ_c x i) parabLensBdry4D)
  hΦ_bij : ∀ x i, ∀ z ∈ Metric.thickening (ρ_c x i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col x i z) ∘ Φ_col x i) z)
  W : ∀ x (i : Fin (n x)), FramedWhitneyDiscOnCollar4D r (δ_W x i) K_fill (ρ_c x i) (Φ_col x i)
  hEmb : ∀ x i, Set.InjOn (W x i).wCore parabLens2D
  hMatch_G : ∀ x i, ∀ t s : ℝ, |s| ≤ 1 + δ_s x i → |t| ≤ δ_s x i →
    Φ_col x i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (sub25BInjCapB sep x).disc (φ_A x i (WithLp.toLp 2 ![t, s]))
  y_F : ∀ x, Fin (n x) → Sub25BInjParBIdx S1 sep.hG_eq
  φ_F : ∀ x, Fin (n x) → (Euc 2 ≃ₜ Euc 2)
  hMatch_F : ∀ x i, ∀ s t : ℝ, |s| ≤ 1 + r_F x i → |t| ≤ r_F x i →
    Φ_col x i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (sub25BInjCapB sep (y_F x i)).disc (φ_F x i (WithLp.toLp 2 ![s, t]))
  hW_lf : LocallyFinite fun xi : Σ x, Fin (n x) => (W xi.1 xi.2).wCore '' parabLens2D
  hW_pw : Pairwise (Disjoint on fun xi : Σ x, Fin (n x) => (W xi.1 xi.2).wCore '' parabLens2D)
  hW_clear_obs : ∀ x i, Disjoint ((W x i).wCore '' parabLens2D)
    (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep (sub25BInjToBranchIdx x))
  hAF_clear : ∀ x i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_F x i → |q 1| ≤ r_F x i →
    (W x i).wCore p ≠ Φ_col x i (parabSheetF q)
  hAG_clear : ∀ x i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ δ_s x i → |q 1| ≤ 1 + δ_s x i →
    (W x i).wCore p ≠ Φ_col x i (parabSheetG q)
  hW_clear_untouched : ∀ x i (y : Sub25BInjParBIdx S1 sep.hG_eq) (v : ClosedD2),
    (sub25BInjCapB sep y).disc.core v ∈ (W x i).wCore '' parabLens2D →
      (y = y_F x i ∧ v.1 ∈ φ_F x i '' {q : Euc 2 | |q 0| < 1 + r_F x i ∧ |q 1| < r_F x i}) ∨
      (y = x ∧ v.1 ∈ φ_A x i '' {p : Euc 2 | |p 0| < δ_s x i ∧ |p 1| < 1 + δ_s x i})
  hCover_hits : ∀ (x y : Sub25BInjParBIdx S1 sep.hG_eq) (u v : ClosedD2),
    (x, u) ≠ (y, v) →
    (sub25BInjCapB sep x).disc.core u = (sub25BInjCapB sep y).disc.core v →
      (∃ i : Fin (n x), u.1 ∈ φ_A x i '' {p : Euc 2 | p 0 = 0 ∧ |p 1| ≤ 1}) ∨
      (∃ j : Fin (n y), v.1 ∈ φ_A y j '' {p : Euc 2 | p 0 = 0 ∧ |p 1| ≤ 1})
  hDiam : ∀ x, HasControlDiameter r η_sep
    (Set.range (sub25BInjCapB sep x).disc.framing ∪ ⋃ i : Fin (n x), (W x i).wCore '' parabLens2D)

omit [SecondCountableTopology M] in
private lemma lensCore_nonempty
    {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    (W.wCore '' parabLens2D).Nonempty :=
  ⟨W.wCore 0, 0, ⟨by simp, by simp, by simp⟩, rfl⟩

private lemma initialParB_locallyFinite
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    LocallyFinite (fun y : Sub25BInjParBIdx S1 sep.hG_eq =>
      Set.range (sub25BInjCapB sep y).disc.framing) := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  refine extra05E_lf_of_finite_fiber_and_control (η := η_sep) P.continuous_r P.proper_r
    (fun y : Sub25BInjParBIdx S1 sep.hG_eq => y.1) (fun k => ?_)
    (extra05E_stage1_thickening_lf S1) (fun y => ?_) (fun y => (sep.hCpar_small y.1 y.2.1 y.2.2).2)
  · let f : {j : Fin (S1.T k).stage.toThickened.genus // S1.isParTorus k (j.cast (sep.hG_eq k))} →
        Sub25BInjParBIdx S1 sep.hG_eq := fun j => ⟨k, j⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨k', j⟩ hk'
    change k' = k at hk'
    subst hk'
    exact ⟨j, rfl⟩
  · exact ⟨((S1.T y.1).stage.toThickened.basisB y.2.1).map a₀,
      ⟨a₀.1, (sub25BInjCapB sep y).disc.agrees_boundary a₀⟩,
      (S1.T y.1).stage.toThickened.basisB_subset y.2.1 ⟨a₀, rfl⟩⟩

private def untouchedBCore
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (D : CdxAstra25RelativeWhitneyData sep)
    (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x))
    (y : Sub25BInjParBIdx S1 sep.hG_eq) : Set M :=
  let UF : Set (Euc 2) := D.φ_F x i '' {q : Euc 2 | |q 0| < 1 + D.r_F x i ∧ |q 1| < D.r_F x i}
  let UG : Set (Euc 2) := D.φ_A x i '' {p : Euc 2 | |p 0| < D.δ_s x i ∧ |p 1| < 1 + D.δ_s x i}
  (sub25BInjCapB sep y).disc.core ''
    {v : ClosedD2 | ¬ (y = D.y_F x i ∧ v.1 ∈ UF) ∧ ¬ (y = x ∧ v.1 ∈ UG)}

private lemma untouchedBCore_isClosed
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (D : CdxAstra25RelativeWhitneyData sep)
    (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x))
    (y : Sub25BInjParBIdx S1 sep.hG_eq) :
    IsClosed (untouchedBCore sep D x i y) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hUF_open : IsOpen (D.φ_F x i '' {q : Euc 2 | |q 0| < 1 + D.r_F x i ∧ |q 1| < D.r_F x i}) :=
    (D.φ_F x i).isOpenMap _ <|
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  have hUG_open : IsOpen (D.φ_A x i '' {p : Euc 2 | |p 0| < D.δ_s x i ∧ |p 1| < 1 + D.δ_s x i}) :=
    (D.φ_A x i).isOpenMap _ <|
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  have h1 : IsClosed {v : ClosedD2 | ¬ (y = D.y_F x i ∧
      v.1 ∈ D.φ_F x i '' {q : Euc 2 | |q 0| < 1 + D.r_F x i ∧ |q 1| < D.r_F x i})} := by
    by_cases hy : y = D.y_F x i
    · have heq : {v : ClosedD2 | ¬ (y = D.y_F x i ∧
          v.1 ∈ D.φ_F x i '' {q : Euc 2 | |q 0| < 1 + D.r_F x i ∧ |q 1| < D.r_F x i})} =
          Subtype.val ⁻¹' (D.φ_F x i '' {q : Euc 2 | |q 0| < 1 + D.r_F x i ∧ |q 1| < D.r_F x i})ᶜ := by
        ext v; simp [hy]
      rw [heq]
      exact hUF_open.isClosed_compl.preimage continuous_subtype_val
    · simp [hy]
  have h2 : IsClosed {v : ClosedD2 | ¬ (y = x ∧
      v.1 ∈ D.φ_A x i '' {p : Euc 2 | |p 0| < D.δ_s x i ∧ |p 1| < 1 + D.δ_s x i})} := by
    by_cases hy : y = x
    · have heq : {v : ClosedD2 | ¬ (y = x ∧
          v.1 ∈ D.φ_A x i '' {p : Euc 2 | |p 0| < D.δ_s x i ∧ |p 1| < 1 + D.δ_s x i})} =
          Subtype.val ⁻¹' (D.φ_A x i '' {p : Euc 2 | |p 0| < D.δ_s x i ∧ |p 1| < 1 + D.δ_s x i})ᶜ := by
        ext v; simp [hy]
      rw [heq]
      exact hUG_open.isClosed_compl.preimage continuous_subtype_val
    · simp [hy]
  exact ((h1.inter h2).isCompact.image (sub25BInjCapB sep y).disc.core.continuous).isClosed

/-- Simultaneous relative moves with clearance from the two required obstacles. -/
theorem cdxAstra25_fresh_separator_of_relative_whitney
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (D : CdxAstra25RelativeWhitneyData sep) :
    ∃ sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1,
      sep'.M_A1 = sep.M_A1 ∧ sep'.M_B1 = sep.M_B1 ∧
      sep'.Z_fill_sep = sep.Z_fill_sep ∧
      (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep' x).disc.core u =
          (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  classical
  obtain ⟨V_vor, hVvor_open, hVvor_sub, hVvor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
      (fun xi : Σ x, Fin (D.n x) => (D.W xi.1 xi.2).wCore '' parabLens2D)
      D.hW_lf (fun xi => (v6attack_wCore_isCompact (D.W xi.1 xi.2)).isClosed)
      (fun xi => lensCore_nonempty (D.W xi.1 xi.2)) D.hW_pw
  let A_cpt (x : Sub25BInjParBIdx S1 sep.hG_eq) : Set M :=
    Set.range (sub25BInjCapB sep x).disc.framing ∪
      ⋃ i : Fin (D.n x), (D.W x i).wCore '' parabLens2D
  have hAcpt_cpt (x : Sub25BInjParBIdx S1 sep.hG_eq) : IsCompact (A_cpt x) :=
    (isCompact_range (sub25BInjCapB sep x).disc.framing.continuous).union
      (isCompact_iUnion fun i => v6attack_wCore_isCompact (D.W x i))
  have hDiamEx (x : Sub25BInjParBIdx S1 sep.hG_eq) :=
    sub24_hasControlDiameter_thickening P.continuous_r η_sep (hAcpt_cpt x) (D.hDiam x)
  choose δ_diam hδdiam_pos hδdiam_small using hDiamEx
  let U_W (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : Set M :=
    V_vor ⟨x, i⟩ ∩ Metric.thickening (δ_diam x) (A_cpt x)
  have hUW_open (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : IsOpen (U_W x i) :=
    (hVvor_open ⟨x, i⟩).inter Metric.isOpen_thickening
  have hUW_sub (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) :
      (D.W x i).wCore '' parabLens2D ⊆ U_W x i := fun _ hz =>
    ⟨hVvor_sub ⟨x, i⟩ hz,
      Metric.self_subset_thickening (hδdiam_pos x) _
        (Or.inr (Set.mem_iUnion.mpr ⟨i, hz⟩))⟩
  have hUW_pw : ∀ (x y : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) (j : Fin (D.n y)),
      (⟨x, i⟩ : Σ z, Fin (D.n z)) ≠ ⟨y, j⟩ → Disjoint (U_W x i) (U_W y j) :=
    fun _ _ _ _ hne => (hVvor_pw hne).mono inter_subset_left inter_subset_left
  have hZopen_cl : IsClosed (extra05E_sub25_Zopen Qv S1) :=
    (((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl (x : Sub25BInjParBIdx S1 sep.hG_eq) :
      IsClosed (extra05E_sub25_Zcore sep (sub25BInjToBranchIdx x)) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (extra05E_isClosed_iUnion_MA1_exactDualCore sep)
  have hParB_lf := initialParB_locallyFinite sep
  let L_caps (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : Set M :=
    ⋃ y : Sub25BInjParBIdx S1 sep.hG_eq, untouchedBCore sep D x i y
  have hLcaps_cl (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : IsClosed (L_caps x i) :=
    (hParB_lf.subset fun y =>
      (Set.image_subset_range _ _).trans (sub25BInjCapB sep y).disc.range_core_subset).isClosed_iUnion
      fun y => untouchedBCore_isClosed sep D x i y
  let L_glob (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : Set M :=
    (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep (sub25BInjToBranchIdx x)) ∪ L_caps x i
  have hLglob_cl (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : IsClosed (L_glob x i) :=
    (hZopen_cl.union (hZcore_cl x)).union (hLcaps_cl x i)
  have hW_disj_Lglob (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) :
      Disjoint ((D.W x i).wCore '' parabLens2D) (L_glob x i) := by
    refine (D.hW_clear_obs x i).union_right ?_
    rw [Set.disjoint_left]
    rintro _ hW hCap
    rcases Set.mem_iUnion.mp hCap with ⟨y, v, ⟨hnotF, hnotG⟩, hvEq⟩
    rcases D.hW_clear_untouched x i y v (hvEq.symm ▸ hW) with hF | hG
    · exact hnotF hF
    · exact hnotG hG
  have hKobs_sub_L (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) :
      stage3WhitneyObstacle P Qv.Q.S.F' ⊆ L_glob x i :=
    (subset_union_left.trans (subset_union_left.trans subset_union_left)).trans
      ((subset_union_right.trans subset_union_left).trans
        (subset_union_left.trans subset_union_left))
  have hBdy_sub_L (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) :
      Set.range ((S1.T x.1).stage.toThickened.basisB x.2.1).map ⊆ L_glob x i :=
    (((S1.T x.1).stage.toThickened.basisB_subset x.2.1).trans
      (Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) x.1)).trans
      ((subset_union_left.trans subset_union_left).trans
        (subset_union_left.trans subset_union_left))
  have hMove (x : Sub25BInjParBIdx S1 sep.hG_eq) :=
    sub25BInj_seq_embedded_whitney_moves_cap (D.n x) (sub25BInjCapB sep x)
      (D.hδs0 x) (D.hρc0 x) (D.hρc1 x) (D.hδs_le x) (D.hrF0 x) (D.hrF_le x)
      (D.φ_A x) (D.hφA_cd x) (D.hφA_inv x) (D.hφA_ball x) (D.hStrip_pw x)
      (D.hΦ_sm x) (D.hΦ_inj x) (D.hΦ_bij x) (D.W x) (D.hEmb x) (D.hMatch_G x)
      (D.hAF_clear x) (D.hAG_clear x) (hUW_open x) (hUW_sub x) (hLglob_cl x)
      (hW_disj_Lglob x) (hKobs_sub_L x) (hBdy_sub_L x)
  choose t_0 s_0 C_new S_thin hts hS_U hS_L hC_half hC_out hC_inS hC_rng hC_inj hC_AF hC_AG using hMove
  let P_G (x : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) : Set (Euc 2) :=
    {p : Euc 2 | |p 0| ≤ t_0 x i ∧ |p 1| ≤ s_0 x i}
  let C_parB' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
      S1.isParTorus k (j.cast (sep.hG_eq k)) →
        SmoothCap4D ((S1.T k).stage.toThickened.basisB j) :=
    fun k j h => C_new ⟨k, ⟨j, h⟩⟩
  have hCollar : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (p : StandardHandle),
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      let j' := j.cast (sep.hG_eq k)
      let l := S1.parTorusLabel k j' h
      let sgn := S1.parTorusSgn k j' h
      let hb := S1.parTorus_bounds k j' h
      (C_parB' k j h).disc.framing p =
        ((outCaps.toF3S2.clean.capB l).swarmParSubCap sgn
          (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p := fun k j h p hp =>
    (hC_half ⟨k, ⟨j, h⟩⟩ p hp).trans (sep.hCpar_collar k j h p hp).2
  have hSmall : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      HasControlDiameter r η_sep (Set.range (C_parB' k j h).disc.framing) := fun k j h => by
    let x : Sub25BInjParBIdx S1 sep.hG_eq := ⟨k, ⟨j, h⟩⟩
    refine (hδdiam_small x).mono ?_
    refine (hC_rng x).trans (union_subset ?_ (Set.iUnion_subset fun i => ?_))
    · exact subset_union_left.trans (Metric.self_subset_thickening (hδdiam_pos x) _)
    · exact (hS_U x i).trans inter_subset_right
  have hDisjM1 : ∀ m k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint (Set.range (C_parB' k j h).disc.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    intro m k j h
    let x : Sub25BInjParBIdx S1 sep.hG_eq := ⟨k, ⟨j, h⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
    by_cases hmv : ∃ i : Fin (D.n x), u.1 ∈ D.φ_A x i '' P_G x i
    · rcases hmv with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hS_L x i) (hC_inS x i u hi)
        (Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))))
    · push Not at hmv
      rw [hC_out x u hmv] at hm
      exact Set.disjoint_left.mp (sep.hCpar_disj_M1 m k j h).2 ⟨u, rfl⟩ hm
  have hOwnStage1 : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    intro k j h
    let x : Sub25BInjParBIdx S1 sep.hG_eq := ⟨k, ⟨j, h⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
    by_cases hmv : ∃ i : Fin (D.n x), u.1 ∈ D.φ_A x i '' P_G x i
    · rcases hmv with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hS_L x i) (hC_inS x i u hi)
        (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hm⟩)))))
    · push Not at hmv
      rw [hC_out x u hmv] at hm
      exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu, rfl⟩ hm
  have hExt : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint (Set.range (C_parB' k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k) := by
    intro k j h
    let x : Sub25BInjParBIdx S1 sep.hG_eq := ⟨k, ⟨j, h⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hm
    by_cases hmv : ∃ i : Fin (D.n x), u.1 ∈ D.φ_A x i '' P_G x i
    · rcases hmv with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hS_L x i) (hC_inS x i u hi)
        (Or.inl (Or.inr (Or.inl hm)))
    · push Not at hmv
      rw [hC_out x u hmv] at hm
      exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u, rfl⟩ hm
  have hObs : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) := by
    intro k j h
    let x : Sub25BInjParBIdx S1 sep.hG_eq := ⟨k, ⟨j, h⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
    by_cases hmv : ∃ i : Fin (D.n x), u.1 ∈ D.φ_A x i '' P_G x i
    · rcases hmv with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hS_L x i) (hC_inS x i u hi)
        (Or.inl (Or.inl (Or.inl (Or.inr hm))))
    · push Not at hmv
      rw [hC_out x u hmv] at hm
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu, rfl⟩ hm
  have hCresc : ∀ m k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      Disjoint ((C_parB' k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
    intro m k j h
    let x : Sub25BInjParBIdx S1 sep.hG_eq := ⟨k, ⟨j, h⟩⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
    by_cases hmv : ∃ i : Fin (D.n x), u.1 ∈ D.φ_A x i '' P_G x i
    · rcases hmv with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hS_L x i) (hC_inS x i u hi)
        (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))))
    · push Not at hmv
      rw [hC_out x u hmv] at hm
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u, hu, rfl⟩ hm
  let sep' := caseASep_replace_sep_CparB sep C_parB' hCollar hSmall hDisjM1 hOwnStage1 hExt hObs hCresc
  -- Helper: a moved point `(x, i, u)` cannot hit any unmoved point `(y, v)` (`(x, u) ≠ (y, v)`).
  have hMove_vs_unmoved : ∀ (x y : Sub25BInjParBIdx S1 sep.hG_eq) (i : Fin (D.n x)) (u v : ClosedD2),
      u.1 ∈ D.φ_A x i '' P_G x i → (∀ j : Fin (D.n y), v.1 ∉ D.φ_A y j '' P_G y j) →
      (x, u) ≠ (y, v) → (C_new x).disc.core u ≠ (C_new y).disc.core v := by
    intro x y i u v hu hv hne hEq
    rw [hC_out y v hv] at hEq
    by_cases hF : y = D.y_F x i ∧ v.1 ∈ D.φ_F x i '' {q : Euc 2 | |q 0| < 1 + D.r_F x i ∧ |q 1| < D.r_F x i}
    · rcases hF with ⟨rfl, q, hq, hqv⟩
      have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
      have hmF := D.hMatch_F x i (q 0) (q 1) hq.1.le hq.2.le
      rw [← hq_vec, hqv, v6attack_discCoreMap4D_eq_core] at hmF
      exact hC_AF x i u hu q hq.1.le hq.2.le (hEq.trans hmF.symm)
    · by_cases hG : y = x ∧ v.1 ∈ D.φ_A x i '' {p : Euc 2 | |p 0| < D.δ_s x i ∧ |p 1| < 1 + D.δ_s x i}
      · rcases hG with ⟨rfl, q, hq, hqv⟩
        have hq_vec : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
        have hmG := D.hMatch_G y i (q 0) (q 1) hq.2.le hq.1.le
        rw [← hq_vec, hqv, v6attack_discCoreMap4D_eq_core] at hmG
        have hu_eq : u.1 = D.φ_A y i q := hC_AG y i u hu q hq.1.le hq.2.le (hEq.trans hmG.symm)
        exact hne (Prod.ext rfl (Subtype.ext (hu_eq.trans hqv)))
      · have hmemL : (sub25BInjCapB sep y).disc.core v ∈ L_glob x i :=
          Or.inr (Set.mem_iUnion.mpr ⟨y, v, ⟨hF, hG⟩, rfl⟩)
        exact Set.disjoint_left.mp (hS_L x i) (hC_inS x i u hu) (hEq.symm ▸ hmemL)
  refine ⟨sep',rfl,rfl,rfl,?_⟩
  have hIn_idx : ∀ (x y : Sub25BInjParBIdx S1 sep.hG_eq) (u v : ClosedD2),
      (C_new x).disc.core u = (C_new y).disc.core v → (x, u) = (y, v) := by
    intro x y u v hEq
    by_contra hne
    by_cases hmx : ∃ i : Fin (D.n x), u.1 ∈ D.φ_A x i '' P_G x i
    · rcases hmx with ⟨i, hi⟩
      by_cases hmy : ∃ j : Fin (D.n y), v.1 ∈ D.φ_A y j '' P_G y j
      · rcases hmy with ⟨j, hj⟩
        by_cases hij : (⟨x, i⟩ : Σ z, Fin (D.n z)) = ⟨y, j⟩
        · have hx_eq : x = y := congrArg Sigma.fst hij
          subst hx_eq
          have hi_eq : i = j := eq_of_heq (Sigma.mk.inj hij).2
          subst hi_eq
          exact hne (Prod.ext rfl (hC_inj x i hi hj hEq))
        · exact Set.disjoint_left.mp (hUW_pw x y i j hij)
            (hS_U x i (hC_inS x i u hi)) (hEq ▸ hS_U y j (hC_inS y j v hj))
      · push Not at hmy
        exact hMove_vs_unmoved x y i u v hi hmy hne hEq
    · push Not at hmx
      by_cases hmy : ∃ j : Fin (D.n y), v.1 ∈ D.φ_A y j '' P_G y j
      · rcases hmy with ⟨j, hj⟩
        exact hMove_vs_unmoved y x j v u hj hmx (Ne.symm hne) hEq.symm
      · push Not at hmy
        rw [hC_out x u hmx, hC_out y v hmy] at hEq
        rcases D.hCover_hits x y u v hne hEq with ⟨i, p, hp, hpu⟩ | ⟨j, p, hp, hpv⟩
        · exact hmx i ⟨p, ⟨by rw [hp.1, abs_zero]; exact (hts x i).1.le, hp.2.trans (hts x i).2.2.1.le⟩, hpu⟩
        · exact hmy j ⟨p, ⟨by rw [hp.1, abs_zero]; exact (hts y j).1.le, hp.2.trans (hts y j).2.2.1.le⟩, hpv⟩
  intro bx by_ u v hbx hby hEq
  rcases bx with ⟨kx, ⟨jx | jx, hpx⟩⟩; · simp at hbx
  rcases by_ with ⟨ky, ⟨jy | jy, hpy⟩⟩; · simp at hby
  have hxy := hIn_idx ⟨kx, ⟨jx, hpx⟩⟩ ⟨ky, ⟨jy, hpy⟩⟩ u v hEq
  have hsig : (⟨kx, ⟨jx, hpx⟩⟩ : Sub25BInjParBIdx S1 sep.hG_eq) = ⟨ky, ⟨jy, hpy⟩⟩ :=
    congrArg Prod.fst hxy
  have huv : u = v := congrArg Prod.snd hxy
  have hk : kx = ky := congrArg Sigma.fst hsig
  subst hk
  have hj_sub : (⟨jx, hpx⟩ : {j : Fin (S1.T kx).stage.toThickened.genus //
      S1.isParTorus kx (j.cast (sep.hG_eq kx))}) = ⟨jy, hpy⟩ :=
    eq_of_heq (Sigma.mk.inj hsig).2
  have hj : jx = jy := congrArg Subtype.val hj_sub
  subst hj
  exact Prod.ext rfl huv

end CleanBBWhitneyElim

/-- The relative Whitney moves give all six inner tests on the given separator. -/
theorem cdxAstra25_innerCandidate_of_relative_whitney
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η Qv hLift oc S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η) P Qv hLift)
    (D : CdxAstra25RelativeWhitneyData sep) :
    CdxUltra25BInnerCandidateGeom sep :=
  (cdxAstra25_innerCandidate_iff_base_preserving_separator sep hFull).mpr
    (cdxAstra25_fresh_separator_of_relative_whitney sep hFull D)

/-- On an already jointly injective B family the empty collection is
an admissible collection of relative moves, even if an inner core visits a
point of the swept model slab outside the actual cap cores. -/
theorem cdxAstra25_empty_whitney_of_initialBCores
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv} {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η Qv hLift oc S1) (hi : CdxUltra25BInitialBCores sep) :
    Nonempty (CdxAstra25RelativeWhitneyData sep) := by
  classical
  refine ⟨{ n := fun _ => 0, K_fill := ∅,
            hCover_hits := by
              rintro ⟨k, j, h⟩ ⟨l, t, g⟩ u v hne he
              have hpair := hi (sub25BInjToBranchIdx ⟨k,j,h⟩) (sub25BInjToBranchIdx ⟨l,t,g⟩) u v rfl rfl he
              cases congrArg Sigma.fst (congrArg Prod.fst hpair)
              obtain ⟨_,ht⟩ := Sigma.mk.inj (congrArg Prod.fst hpair)
              have hj := Sum.inr.inj (congrArg Subtype.val (eq_of_heq ht))
              subst hj
              have huv : u = v := congrArg Prod.snd hpair
              exact (hne (Prod.ext rfl huv)).elim,
            hDiam := by
              intro x
              simpa [sub25BInjCapB] using (sep.hCpar_small x.1 x.2.1 x.2.2).2,
            hW_lf := by
              intro m
              exact ⟨Set.univ, Filter.univ_mem, Set.finite_empty.subset (fun i _ => Fin.elim0 i.2)⟩,
            hW_pw := by
              intro i
              exact Fin.elim0 i.2,
            hStrip_pw := by
              intro x i
              exact Fin.elim0 i,
            δ_W := fun _ i => Fin.elim0 i,
            ρ_c := fun _ i => Fin.elim0 i,
            δ_s := fun _ i => Fin.elim0 i,
            r_F := fun _ i => Fin.elim0 i,
            hδs0 := fun _ i => Fin.elim0 i,
            hρc0 := fun _ i => Fin.elim0 i,
            hρc1 := fun _ i => Fin.elim0 i,
            hδs_le := fun _ i => Fin.elim0 i,
            hrF0 := fun _ i => Fin.elim0 i,
            hrF_le := fun _ i => Fin.elim0 i,
            φ_A := fun _ i => Fin.elim0 i,
            hφA_cd := fun _ i => Fin.elim0 i,
            hφA_inv := fun _ i => Fin.elim0 i,
            hφA_ball := fun _ i => Fin.elim0 i,
            Φ_col := fun _ i => Fin.elim0 i,
            hΦ_sm := fun _ i => Fin.elim0 i,
            hΦ_inj := fun _ i => Fin.elim0 i,
            hΦ_bij := fun _ i => Fin.elim0 i,
            W := fun _ i => Fin.elim0 i,
            hEmb := fun _ i => Fin.elim0 i,
            hMatch_G := fun _ i => Fin.elim0 i,
            y_F := fun _ i => Fin.elim0 i,
            φ_F := fun _ i => Fin.elim0 i,
            hMatch_F := fun _ i => Fin.elim0 i,
            hW_clear_obs := fun _ i => Fin.elim0 i,
            hAF_clear := fun _ i => Fin.elim0 i,
            hAG_clear := fun _ i => Fin.elim0 i,
            hW_clear_untouched := fun _ i => Fin.elim0 i }⟩

/-- The existential factory can be expressed exactly using the relative
Whitney data. The reverse direction uses the empty family on a clean
separator, so this entails no Whitney requirement on every separator. -/
theorem cdxAstra25_factory_iff_relative_whitney_choice :
    CdxUltra25BInnerCandidateFactory ↔ CdxUltra25BPostSeparationChoice
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => Nonempty (CdxAstra25RelativeWhitneyData sep)) := by
  constructor
  · intro factory η M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
    obtain ⟨sep,hi⟩ := cdxAstra25_factory_iff_injective_separator_choice.mp factory
      η Qv hLift hFull oc S1 hSep
    exact ⟨sep,cdxAstra25_empty_whitney_of_initialBCores sep hi⟩
  · intro choice η M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
    obtain ⟨sep,⟨D⟩⟩ := choice η Qv hLift hFull oc S1 hSep
    exact ⟨sep,cdxAstra25_innerCandidate_of_relative_whitney sep hFull D⟩

#print axioms CdxAstra25RelativeWhitneyData
#print axioms cdxAstra25_empty_whitney_of_initialBCores
#print axioms cdxAstra25_factory_iff_relative_whitney_choice
#print axioms cdxAstra25_whitney_requires_initial_slab_clearance
#print axioms cdxAstra25_fresh_separator_of_relative_whitney
#print axioms cdxAstra25_innerCandidate_of_relative_whitney
end Poincare4DModern.Core
