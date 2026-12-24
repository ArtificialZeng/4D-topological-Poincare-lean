import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_31_UniformNormalCorridor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A simultaneous compact reservation for Case-A interior
continuations. The initial horizontal floor is a prescribed positive
function of the parent label; neither the precise longitude angle
nor the terminal offset is prescribed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep}

/-- Uniform positive distance in the second normal coordinate from the
generic cores over the full B outer half collar. The exact dual-core
field, not a selected Body, ensures this terminal slab. -/
theorem cdx25p1_generic_cores_clear_terminal_slab
    (m : Qv.Q.S.κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧
      Disjoint ((sep.M_B1 m).disc.framing '' {p : StandardHandle |
        (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ |(p.2 : Euc 2) 1| ≤ δ})
        (⋃ z, Set.range (G.C z).disc.core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Z : Set M := ⋃ z, Set.range (G.C z).disc.core
  have hZcl : IsClosed Z :=
    (G.lf.subset fun z => (G.C z).disc.range_core_subset).isClosed_iUnion
      fun z => (isCompact_range (G.C z).disc.core.continuous).isClosed
  let B : Set StandardHandle := (sep.M_B1 m).disc.framing ⁻¹' Z ∩
    {p | (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  have hBcl : IsClosed B := (hZcl.preimage (sep.M_B1 m).disc.framing.continuous).inter
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
  have hP (p : StandardHandle) (hp : p ∈ B) : 0 < |(p.2 : Euc 2) 1| := by
    refine abs_pos.mpr ?_
    intro he
    have hslab : (sep.M_B1 m).disc.framing p ∈
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      Or.inl (Or.inr ⟨p,⟨hp.2,he⟩,rfl⟩)
    obtain ⟨z,hz⟩ := mem_iUnion.mp hp.1
    exact Set.disjoint_left.mp (G.core_disj z) hz
      (Or.inr (mem_iUnion.mpr ⟨m,Or.inr hslab⟩))
  by_cases hne : B.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hBcl.isCompact.exists_isMinOn hne
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).abs.continuousOn
    let δ := min (1/8 : ℝ) (|(p.2 : Euc 2) 1|/2)
    refine ⟨δ,lt_min (by norm_num) (half_pos (hP p hp)),min_le_left _ _,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    have hle : |(p.2 : Euc 2) 1| ≤ |(q.2 : Euc 2) 1| :=
      hmin (show q ∈ B from ⟨hqZ,hq.1⟩)
    have hge : |(q.2 : Euc 2) 1| ≤ |(p.2 : Euc 2) 1|/2 :=
      hq.2.trans (min_le_right _ _)
    linarith [hP p hp]
  · refine ⟨1/8,by norm_num,le_rfl,?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨q,hq,rfl⟩ hqZ
    exact hne ⟨q,⟨hqZ,hq.1⟩⟩

def cdx25p1_BNormalCorridor (lam δ : ℝ) : Set ClosedD2 :=
  {v | ‖(v : Euc 2)‖ ≤ 3/4 ∧ (lam ≤ (v : Euc 2) 0 ∨ |(v : Euc 2) 1| ≤ δ)}

theorem cdx25p1_BNormalCorridor_compact (lam δ : ℝ) :
    IsCompact (cdx25p1_BNormalCorridor lam δ) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    (continuous_subtype_val : Continuous (Subtype.val : ClosedD2 → Euc 2))
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    (continuous_subtype_val : Continuous (Subtype.val : ClosedD2 → Euc 2))
  exact ((isClosed_le continuous_subtype_val.norm continuous_const).inter
    ((isClosed_le continuous_const h0).union (isClosed_le h1.abs continuous_const))).isCompact

/-- A single compact corridor in the original parent collar, uniform in
every pair of selected angles and terminal offsets that stays in its
normal region. The radial lower edge can exceed any prescribed a < 1. -/
theorem cdx25p1_exists_B_core_clear_normal_band
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) {lam a : ℝ} (hlam : 0 < lam) (ha : a < 1) :
    ∃ δ lo : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ max a (3/4 : ℝ) ≤ lo ∧ lo < 1 ∧
      Disjoint ((sep.M_B1 m).disc.framing '' {p : StandardHandle |
        lo ≤ ‖(p.1 : Euc 2)‖ ∧ p.2 ∈ cdx25p1_BNormalCorridor lam δ})
        (⋃ z, Set.range (G.C z).disc.core) := by
  obtain ⟨δ,hδ,hδ8,hTerm⟩ := cdx25p1_generic_cores_clear_terminal_slab (G := G) m
  let C := cdx25p1_BNormalCorridor lam δ
  let C₀ : Set ClosedD2 := {v | lam ≤ (v : Euc 2) 0}
  have hPos := cdx25p1_B_normal_trace_clear_generic_cores (G := G) hFull m C₀
    (fun z _ _ v hv hv0 => by
      have hh : lam ≤ (v : Euc 2) 0 := hv
      linarith)
  let Z : Set M := ⋃ z, Set.range (G.C z).disc.core
  have hZcl : IsClosed Z :=
    (G.lf.subset fun z => (G.C z).disc.range_core_subset).isClosed_iUnion
      fun z => (isCompact_range (G.C z).disc.core.continuous).isClosed
  have hBdy : Disjoint ((sep.M_B1 m).disc.framing ''
      {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ p.2 ∈ C}) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,⟨hp,hpC⟩,rfl⟩ hz
    rcases hpC.2 with h0 | h1
    · exact Set.disjoint_left.mp hPos ⟨p,⟨hp,h0⟩,rfl⟩ hz
    · exact Set.disjoint_left.mp hTerm ⟨p,⟨by linarith,h1⟩,rfl⟩ hz
  obtain ⟨lo,hlo,hlo1,hDisj⟩ := cdx25p1_compact_normal_band_clear_closed (sep.M_B1 m)
    C (cdx25p1_BNormalCorridor_compact lam δ) Z hZcl hBdy (max_lt ha (by norm_num : (3/4 : ℝ) < 1))
  exact ⟨δ,lo,hδ,hδ8,hlo,hlo1,hDisj⟩

def cdx25p1_BInteriorCorridor (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (m : Qv.Q.S.κ) (lam δ lo hi : ℝ) : Set M :=
  (sep.M_B1 m).disc.framing '' {p : StandardHandle |
    lo ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ hi ∧ p.2 ∈ cdx25p1_BNormalCorridor lam δ}

/-- Simultaneous global reservation suitable for module 29. Every
corridor is compact; local finiteness follows from the actual parent
caps, and every corridor misses Stage 1 and the generic core/seam union.
No angular lower bound is inferred from a coarse plan. -/
theorem cdx25p1_exists_global_B_interior_reservation
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ δ lo hi : Qv.Q.S.κ → ℝ,
      (∀ m, 0 < δ m ∧ δ m ≤ 1/8 ∧ max (a m) (3/4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
      let Z := ⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m)
      IsClosed Z ∧ (∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening) ∧
        Disjoint Z (cdxUltra25_genericCoreSeamUnion G) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  choose δ lo hδ hδ8 hlo hlo1 hCore using fun m =>
    cdx25p1_exists_B_core_clear_normal_band (G := G) hFull m (hlam m) (ha m)
  let hi (m : Qv.Q.S.κ) := (lo m + 1)/2
  have hhi (m : Qv.Q.S.κ) : lo m < hi m ∧ hi m < 1 := by
    dsimp [hi]; constructor <;> linarith [hlo1 m]
  let X (m : Qv.Q.S.κ) := cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m)
  have hXcomp (m : Qv.Q.S.κ) : IsCompact (X m) := by
    apply IsCompact.image _ (sep.M_B1 m).disc.framing.continuous
    have hn : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) := (continuous_subtype_val.comp continuous_fst).norm
    have hL : IsClosed {p : StandardHandle | lo m ≤ ‖(p.1 : Euc 2)‖} := isClosed_le continuous_const hn
    have hR : IsClosed {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ hi m} := isClosed_le hn continuous_const
    exact (hL.inter (hR.inter ((cdx25p1_BNormalCorridor_compact (lam m) (δ m)).isClosed.preimage continuous_snd))).isCompact
  have hXlf : LocallyFinite X :=
    (s2b_sep_MB1_lf sep).subset fun m => Set.image_subset_range _ _
  have hStage (k : Qv.Q.S.κ) : Disjoint (⋃ m, X m) (S1.T k).stage.toThickened.thickening := by
    refine disjoint_iUnion_left.mpr fun m => ?_
    rw [Set.disjoint_left]
    rintro _ ⟨p,⟨hp,hp1,hpN⟩,rfl⟩ hm
    have hpHalf : (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by
      have h := (le_max_right (a m) (3/4 : ℝ)).trans ((hlo m).trans hp)
      linarith
    have hpOpen : (p.1 : Euc 2) ∈ OpenD2 :=
      mem_ball_zero_iff.mpr (hp1.trans_lt (hhi m).2)
    exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hClear sep m false p hpHalf hpOpen).1 k hm
  refine ⟨δ,lo,hi,fun m => ⟨hδ m,hδ8 m,hlo m,(hhi m).1,(hhi m).2⟩,?_,hStage,?_⟩
  · exact hXlf.isClosed_iUnion fun m => (hXcomp m).isClosed
  · rw [Set.disjoint_left]
    intro z hz hZ
    obtain ⟨m,hm⟩ := mem_iUnion.mp hz
    obtain ⟨x,hx⟩ := mem_iUnion.mp hZ
    rcases hx with hc | hs
    · obtain ⟨p,hp,rfl⟩ := hm
      exact Set.disjoint_left.mp (hCore m) ⟨p,⟨hp.1,hp.2.2⟩,rfl⟩
        (mem_iUnion.mpr ⟨x,hc⟩)
    · have hs1 : z ∈ (S1.T x.1).stage.toThickened.thickening := by
        rcases x with ⟨k,⟨j|j,hpar⟩⟩
        · exact (S1.T k).stage.toThickened.basisA_subset j hs
        · exact (S1.T k).stage.toThickened.basisB_subset j hs
      exact Set.disjoint_left.mp (hStage x.1) hz hs1

#print axioms cdx25p1_generic_cores_clear_terminal_slab
#print axioms cdx25p1_BNormalCorridor_compact
#print axioms cdx25p1_exists_B_core_clear_normal_band
#print axioms cdx25p1_exists_global_B_interior_reservation
end Poincare4DModern.Core
