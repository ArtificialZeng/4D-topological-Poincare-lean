import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_06_EmbeddedBranchStabilization4D

/-!
# Arbitrarily small stabilization tests for the frozen ChildA factory
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Replace
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}


/-- Replacing one branch by a carrier subset gives another admissible global
Body with all other branches untouched. -/
def cdx25p1_replaceBranch (Body : Extra05ESub25BodyData G)
    (B : Extra05ESub25BodyBranch G x) (hB : B.bodyEnv ⊆ (Body.branch x).bodyEnv) :
    Extra05ESub25BodyData G where
  branch := Function.update Body.branch x B
  bodies_pw := by
    intro y z hyz
    by_cases hy : y = x
    · subst y
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hyz)]
      exact (Body.bodies_pw hyz).mono_left hB
    · by_cases hz : z = x
      · subst z
        simp only [Function.update_self, Function.update_of_ne hy]
        exact (Body.bodies_pw hyz).mono_right hB
      · simp only [Function.update_of_ne hy, Function.update_of_ne hz]
        exact Body.bodies_pw hyz

/-- Thinning an embedded branch preserves all its literal clearance fields,
the boundary, and the full-body subset relation. -/
def cdx25p1_thinEmbedded (E : Extra05ESub25EmbeddedBody G x)
    {ρ r₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Extra05ESub25EmbeddedBody G x where
  C := E.C.thinNormal hρ0 hρ1 hr0 hr1
  hInj := SwarmV5Close.v5c_thinNormal_injective E.C E.hInj hρ0 hρ1 hr0 hr1
  hSub_G := (E.C.thinNormal_range_subset hρ0 hρ1 hr0 hr1).trans E.hSub_G
  hOpen_lower := E.hOpen_lower.mono_left (E.C.thinNormal_open_subset hρ0 hρ1 hr0 hr1)
  hOpen_obs := E.hOpen_obs.mono_left (E.C.thinNormal_open_subset hρ0 hρ1 hr0 hr1)
  hRange_clear_exact := fun m => (E.hRange_clear_exact m).mono_left
    (E.C.thinNormal_range_subset hρ0 hρ1 hr0 hr1)
  hRange_clear_MA1 := fun m => (E.hRange_clear_MA1 m).mono_left
    (E.C.thinNormal_range_subset hρ0 hρ1 hr0 hr1)
  hRange_clear_crescent := fun m => (E.hRange_clear_crescent m).mono_left
    (E.C.thinNormal_range_subset hρ0 hρ1 hr0 hr1)
  hRange_clear_ext := E.hRange_clear_ext.mono_left (E.C.thinNormal_range_subset hρ0 hρ1 hr0 hr1)

/-- Every open core point outside a closed obstacle admits an arbitrarily
small legal puncture block after a normal thinning of the embedded branch. -/
theorem cdx25p1_embedded_block_disjoint_of_core_not_mem
    (E : Extra05ESub25EmbeddedBody G x)
    (Z : Set M) (hZ : IsClosed Z)
    (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2)
    (hNot : E.C.disc.core u ∉ Z) :
    ∃ (E' : Extra05ESub25EmbeddedBody G x) (δ : ℝ),
      0 < δ ∧ ‖(u : Euc 2)‖ + δ < 1 ∧
      Set.range E'.C.disc.framing ⊆ Set.range E.C.disc.framing ∧
      Disjoint (E'.C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2) - u‖ ≤ δ}) Z := by
  let q : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hOpen : IsOpen (E.C.disc.framing ⁻¹' Zᶜ) :=
    hZ.isOpen_compl.preimage E.C.disc.framing.continuous
  have hq : q ∈ E.C.disc.framing ⁻¹' Zᶜ := hNot
  obtain ⟨s, hs, hsSub⟩ := Metric.isOpen_iff.mp hOpen q hq
  have hu1 : ‖(u : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hu
  let r₀ := (‖(u : Euc 2)‖ + 1) / 2
  have hr0 : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg (u : Euc 2)]
  have hr1 : r₀ < 1 := by dsimp [r₀]; linarith
  let δ := min (s / 2) ((r₀ - ‖(u : Euc 2)‖) / 2)
  have hδ : 0 < δ := by dsimp [δ, r₀]; exact lt_min (by linarith) (by linarith)
  have hδs : δ < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hδr : ‖(u : Euc 2)‖ + δ < r₀ := by
    have hmin : δ ≤ (r₀ - ‖(u : Euc 2)‖) / 2 := min_le_right _ _
    dsimp [r₀] at *
    linarith
  let ρ := min (s / 2) 1
  have hρ0 : 0 < ρ := lt_min (by linarith) zero_lt_one
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρs : ρ < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  let E' := cdx25p1_thinEmbedded E hρ0 hρ1 hr0 hr1
  refine ⟨E', δ, hδ, hδr.trans hr1, E.C.thinNormal_range_subset hρ0 hρ1 hr0 hr1, ?_⟩
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨p, hp, rfl⟩ hyZ
  have hp0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
    have h := norm_add_le (u : Euc 2) ((p.1 : Euc 2) - u)
    rw [add_sub_cancel] at h
    change ‖(p.1 : Euc 2) - (u : Euc 2)‖ ≤ δ at hp
    linarith
  let p' : StandardHandle := (p.1, ⟨ρ • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ1⟩)
  have hp' : p' ∈ ball q s := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · change dist (p.1 : Euc 2) (u : Euc 2) < s
      rw [dist_eq_norm]
      exact hp.trans_lt hδs
    · change dist (ρ • (p.2 : Euc 2)) 0 < s
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρs
  have hEq : E'.C.disc.framing p = E.C.disc.framing p' := by
    change (E.C.thinNormal hρ0 hρ1 hr0 hr1).disc.framing p = _
    rw [E.C.thinNormal_framing_of_le hρ0 hρ1 hr0 hr1 p hp0, ← E.C.disc.extMap_eq p']
    congr 1
  rw [hEq] at hyZ
  exact (hsSub hp') hyZ

private lemma cdx25p1_target_of_punctured
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin Q.g) :
    B.target (j.cast hG.symm) = Q.target j := by
  subst h
  rfl

private lemma cdx25p1_bA_of_punctured
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin Q.g) :
    B.bA (j.cast hG.symm) = Q.bA j := by
  subst h
  rfl

end Replace

section FactoryTest
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear : P1AStage4Stage1Clear ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (Sel : Extra05EPunctureSelection G)
  (Body : Extra05ESub25BodyData G)

include hFull probe hε hεA hClear Sel


/-- Any genuine admissible Body with an embedded branch whose core leaves
its own target opposite cap produces an actual new global punctured Body
which disproves the universal ChildA factory. -/
theorem cdx25p1_childAFactory_obstruction_of_embedded_core
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (E : Extra05ESub25EmbeddedBody G x) (hE : Body.branch x = .embedded E)
    (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2)
    (hNot : E.C.disc.core u ∉ Set.range
      (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing) :
    ¬ Extra05ESub25_ChildACapFactory := by
  let Z := Set.range (r2bChildAMOppCap sep
    (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing
  have hZ : IsClosed Z := (isCompact_range
    (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing.continuous).isClosed
  obtain ⟨E', δ, hδ, huδ, hSub, hDisj⟩ :=
    cdx25p1_embedded_block_disjoint_of_core_not_mem E Z hZ u hu hNot
  obtain ⟨Q, hQsub, hQ⟩ := cdx25p1_stabilizeEmbedded E' u δ hδ huδ
  let B := Extra05ESub25BodyBranch.punctured Q
  have hBsub : B.bodyEnv ⊆ (Body.branch x).bodyEnv := by
    rw [hE]
    exact hQsub.trans hSub
  let Body' := cdx25p1_replaceBranch Body B hBsub
  have hx : Body'.branch x = B := Function.update_self x B Body.branch
  intro hP2
  obtain ⟨A⟩ := hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body'
  have hgen : (Body'.branch x).genus = Q.g := by rw [hx]; rfl
  let j₀ : Fin Q.g := ⟨0, Q.hg⟩
  let j := j₀.cast hgen.symm
  have hTarget : (Body'.branch x).target j = x := by
    exact (cdx25p1_target_of_punctured hx hgen j₀).trans (hQ j₀).1
  have hA : (Body'.branch x).bA j = Q.bA j₀ := by
    exact cdx25p1_bA_of_punctured hx hgen j₀
  let p := cdx25p1_zeroAtt ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hmemA : ((Body'.branch x).bA j).map p ∈ Z := by
    have h := A.hSub_Mcap x j ⟨p.1, (A.CA x j).disc.agrees_boundary p⟩
    change ((Body'.branch x).bA j).map p ∈ (if ((Body'.branch x).target j).2.1.isRight then _ else _) at h
    rw [hTarget] at h
    dsimp only [Z]
    rwa [r2bChildAMOppCap_range_eq]
  rw [hA] at hmemA
  exact Set.disjoint_left.mp hDisj ((hQ j₀).2 ⟨p, rfl⟩) hmemA

/-- Necessary condition of P2 that refers only to existing embedded branches,
not to a proposed detour or a guessed punctured Body. -/
theorem cdx25p1_childAFactory_forces_embedded_open_core
    (hP2 : Extra05ESub25_ChildACapFactory)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (E : Extra05ESub25EmbeddedBody G x) (hE : Body.branch x = .embedded E) :
    E.C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆ Set.range
      (r2bChildAMOppCap sep (r2bChildATargetLabel sep x) x.2.1.isRight).disc.framing := by
  rintro _ ⟨u, hu, rfl⟩
  by_contra hNot
  exact (cdx25p1_childAFactory_obstruction_of_embedded_core Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep G Sel Body x E hE u hu hNot) hP2

end FactoryTest

#print axioms cdx25p1_replaceBranch
#print axioms cdx25p1_thinEmbedded
#print axioms cdx25p1_embedded_block_disjoint_of_core_not_mem
#print axioms cdx25p1_childAFactory_obstruction_of_embedded_core
#print axioms cdx25p1_childAFactory_forces_embedded_open_core

end Poincare4DModern.Core
