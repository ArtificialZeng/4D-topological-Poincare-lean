import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_20_SelectedBodyLongitudeWitness4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D

/-! Exact body-side clearance at the full B boundary, its compact
normal subcorridors, and the equatorial terminal slab. The input is the
literal selected Body, so no auxiliary thinned B attaching region or
new shell selection is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- The full B attaching region can meet a literal Stage-2 body only
on the original Stage-1 attaching region of that branch. -/
theorem cdx25p1_body_inter_fullB_sub_parBdy
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (m : Qv.Q.S.κ) :
    (Body.branch x).bodyEnv ∩
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      Set.range (extra05E_sub25_parBdry x).map := by
  rintro z ⟨hz,hB⟩
  cases h : Body.branch x with
  | embedded E =>
    rw [h] at hz
    change z ∈ Set.range E.C.disc.framing at hz
    obtain ⟨p,rfl⟩ := hz
    by_cases hp : ‖(p.1 : Euc 2)‖ = 1
    · exact ⟨⟨p,mem_sphere_zero_iff_norm.mpr hp⟩,(E.C.disc.agrees_boundary _).symm⟩
    · have hOpen : (p.1 : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp)
      have hBsub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
          v0Stage4Obs Qv :=
        subset_union_right.trans ((Set.subset_iUnion (fun k =>
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
          (subset_union_right.trans subset_union_left))
      exact False.elim (Set.disjoint_left.mp E.hOpen_obs ⟨p,hOpen,rfl⟩ (hBsub hB))
  | punctured Q =>
    rw [h] at hz
    change z ∈ Q.C.disc.framing '' {p : StandardHandle |
      ∀ j, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖} ∪
      ⋃ j, Q.torusMap j '' modelPuncturedTorus4D at hz
    rcases hz with ⟨p,hp,rfl⟩ | hTor
    · by_cases he : ‖(p.1 : Euc 2)‖ = 1
      · exact ⟨⟨p,mem_sphere_zero_iff_norm.mpr he⟩,(Q.C.disc.agrees_boundary _).symm⟩
      · have hOpen : (p.1 : Euc 2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) he)
        exact False.elim (Set.disjoint_left.mp (Q.hOpenBody_clear_bB m)
          (Or.inl ⟨p,⟨hOpen,hp⟩,rfl⟩) hB)
    · exact False.elim (Set.disjoint_left.mp (Q.hOpenBody_clear_bB m) (Or.inr hTor) hB)

/-- Globally, every contact of the body union with the full B boundary
is contained in the Stage-1 thickening union. -/
theorem cdx25p1_body_union_inter_fullB_sub_stage1
    (Body : Extra05ESub25BodyData G) (m : Qv.Q.S.κ) :
    (⋃ x, (Body.branch x).bodyEnv) ∩
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      ⋃ l, (S1.T l).stage.toThickened.thickening := by
  rintro z ⟨hz,hB⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  have hb := cdx25p1_body_inter_fullB_sub_parBdy Body x m ⟨hx,hB⟩
  rcases x with ⟨k,⟨j | j,hpar⟩⟩
  · exact mem_iUnion.mpr ⟨k,(S1.T k).stage.toThickened.basisA_subset j hb⟩
  · exact mem_iUnion.mpr ⟨k,(S1.T k).stage.toThickened.basisB_subset j hb⟩

/-- A compact set of normal coordinates whose full B outer boundary
trace misses Stage 1 admits a uniform inward radial collar avoiding
the entire actual Stage-2 body family. This also works for closed
normal-path segments and their compact thickenings. -/
theorem cdx25p1_fullB_boundary_normal_corridor
    (Body : Extra05ESub25BodyData G) (m : Qv.Q.S.κ)
    (C : Set ClosedD2) (hC : IsCompact C)
    (hOuter : Disjoint ((sep.M_B1 m).disc.framing ''
      {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ C})
      (⋃ l, (S1.T l).stage.toThickened.thickening))
    {a : ℝ} (ha : a < 1) :
    ∃ b : ℝ, a ≤ b ∧ b < 1 ∧
      Disjoint ((sep.M_B1 m).disc.framing ''
        {p : StandardHandle | b ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ C})
        (⋃ x, (Body.branch x).bodyEnv) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Z : Set M := ⋃ x, (Body.branch x).bodyEnv
  let B : Set StandardHandle := (sep.M_B1 m).disc.framing ⁻¹' Z ∩ Prod.snd ⁻¹' C
  have hBcl : IsClosed B :=
    ((r2b_bodyEnv_union_isClosed Body).preimage (sep.M_B1 m).disc.framing.continuous).inter
      (hC.isClosed.preimage continuous_snd)
  have hBr (p : StandardHandle) (hp : p ∈ B) : ‖(p.1 : Euc 2)‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) ?_
    intro he
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
    have hbd : (sep.M_B1 m).disc.framing p ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map :=
      ⟨q,((sep.M_B1 m).disc.agrees_boundary q).symm⟩
    have hS := cdx25p1_body_union_inter_fullB_sub_stage1 Body m ⟨hp.1,hbd⟩
    exact Set.disjoint_left.mp hOuter ⟨p,⟨he,hp.2⟩,rfl⟩ hS
  by_cases hne : B.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hBcl.isCompact.exists_isMaxOn hne
      ((continuous_subtype_val.comp continuous_fst).norm.continuousOn :
        ContinuousOn (fun q : StandardHandle => ‖(q.1 : Euc 2)‖) B)
    let b := max a ((‖(p.1 : Euc 2)‖ + 1)/2)
    refine ⟨b,le_max_left _ _,max_lt ha (by linarith [hBr p hp]),?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2)‖ := hmax (show q ∈ B from ⟨hqZ,hq.2⟩)
    have hge : (‖(p.1 : Euc 2)‖ + 1)/2 ≤ ‖(q.1 : Euc 2)‖ :=
      (le_max_right _ _).trans hq.1
    linarith [hBr p hp]
  · refine ⟨a,le_rfl,ha,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    exact hne ⟨q,⟨hqZ,hq.2⟩⟩

/-- The exact dual-core slab creates a body-clear band of uniform
positive width across the ENTIRE outer half-annulus, including all
allowed first normal coordinates. This supplies the terminal
horizontal leg of a negative-offset continuation, independently
of the chosen shell parametrization. -/
theorem cdx25p1_body_clear_terminal_slab
    (Body : Extra05ESub25BodyData G) (m : Qv.Q.S.κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      Disjoint ((sep.M_B1 m).disc.framing '' {p : StandardHandle |
        (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ |(p.2 : Euc 2) 1| ≤ δ})
        (⋃ x, (Body.branch x).bodyEnv) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Z : Set M := ⋃ x, (Body.branch x).bodyEnv
  let B : Set StandardHandle := (sep.M_B1 m).disc.framing ⁻¹' Z ∩
    {p | (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  have hBcl : IsClosed B :=
    ((r2b_bodyEnv_union_isClosed Body).preimage (sep.M_B1 m).disc.framing.continuous).inter
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
  have hP (p : StandardHandle) (hp : p ∈ B) : 0 < |(p.2 : Euc 2) 1| := by
    refine abs_pos.mpr ?_
    intro he
    have hslab : (sep.M_B1 m).disc.framing p ∈
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      Or.inl (Or.inr ⟨p,⟨hp.2,he⟩,rfl⟩)
    exact Set.disjoint_left.mp (cdx25B_body_union_clear_exact Body m) hp.1 hslab
  by_cases hne : B.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hBcl.isCompact.exists_isMinOn hne
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).abs.continuousOn
    let δ := min (1/8 : ℝ) (|(p.2 : Euc 2) 1|/2)
    refine ⟨δ,lt_min (by norm_num) (half_pos (hP p hp)),min_le_left _ _,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    have hle : |(p.2 : Euc 2) 1| ≤ |(q.2 : Euc 2) 1| := hmin (show q ∈ B from ⟨hqZ,hq.1⟩)
    have hge : |(q.2 : Euc 2) 1| ≤ |(p.2 : Euc 2) 1|/2 :=
      hq.2.trans (min_le_right _ _)
    linarith [hP p hp]
  · refine ⟨1/8,by norm_num,le_rfl,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    exact hne ⟨q,⟨hqZ,hq.1⟩⟩

#print axioms cdx25p1_body_inter_fullB_sub_parBdy
#print axioms cdx25p1_body_union_inter_fullB_sub_stage1
#print axioms cdx25p1_fullB_boundary_normal_corridor
#print axioms cdx25p1_body_clear_terminal_slab
end Poincare4DModern.Core
