import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03C1_InnerKeptFramedExteriorTubes4D

/-! Simultaneous kept-source bodies can avoid a chosen closed physical
receiver and exterior envelope exactly when the original kept cores
avoid that envelope, provided the latter is disjoint from Stage 1.
The full attaching frames are protected automatically. This removes
a separate positive-normal-width premise on the kept sources. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

private abbrev I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

theorem cdxSolUltra_keptSource_fullBody_clear_closed
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Kdom Kinner : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (hInnerClosed : ∀ x, IsClosed (Kinner x))
    (hInnerSub : ∀ x u, u ∈ Kinner x → u ∈ Kdom x ∧ (u : Euc 2) ∈ OpenD2)
    {Z : Set M} (hZ : IsClosed Z)
    (hZstage : ∀ k, Disjoint (S1.T k).stage.toThickened.thickening Z) :
    (∀ x, Disjoint ((G.C x).disc.core '' Kdom x) Z) ↔
    ∃ C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      let B_inner (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ k, Disjoint (range (sep.M_A1 k).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 k).disc.core) (⋃ x, B x)) ∧
      (∀ k (j : Fin (S1.C k).g),
        Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (⋃ x, B x)) ∧
      (∀ x, B_inner x ⊆ B x) ∧ LocallyFinite B_inner ∧ IsClosed (⋃ x, B_inner x) ∧
      (∀ k, Disjoint (S1.T k).stage.toThickened.thickening (⋃ x, B_inner x)) ∧
      Disjoint (⋃ x, B x) Z := by
  classical
  constructor
  swap
  · rintro ⟨C,hCore,_,_,_,_,_,_,_,_,_,_,_,_,hZB⟩ x
    apply disjoint_left.mpr
    rintro m ⟨u,hu,rfl⟩ hm
    apply disjoint_left.mp hZB _ hm
    refine mem_iUnion.mpr ⟨x,?_⟩
    let p : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
    exact ⟨p,hu,(hCore x u)⟩
  intro hCoreZ
  let J := I (sep := sep)
  obtain ⟨U,hU,ht⟩ := cdxUltra25_thin_kept_base_family (G := G) hFull probe hClear Sel hExt Kdom hClosed hOff
  choose R₀ ρ₀ hR₀ hR₀' hρ₀ hρ₀' hT using fun x : J => (ht x).2
  have hBdy (x : J) : Disjoint (range (s2bParBdry x).map) Z := by
    apply (hZstage x.1).mono_left
    rcases x with ⟨k,⟨j | j,hj⟩⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  choose R₁ ρ₁ hR₁ hR₁' hρ₁ hρ₁' hTz using fun x : J =>
    s2b_exists_thinNormal_disj_closed (G.C x) (hClosed x) hZ (hCoreZ x) (hBdy x)
  let R (x : J) := max (R₀ x) (R₁ x)
  let ρ (x : J) := min (ρ₀ x) (ρ₁ x)
  have hR0 (x : J) : 0 < R x := (hR₀ x).trans_le (le_max_left _ _)
  have hR1 (x : J) : R x < 1 := max_lt (hR₀' x) (hR₁' x)
  have hρ0 (x : J) : 0 < ρ x := lt_min (hρ₀ x) (hρ₁ x)
  have hρ1 (x : J) : ρ x ≤ 1 := (min_le_left _ _).trans (hρ₀' x)
  let C (x : J) := (G.C x).thinNormal (hρ0 x) (hρ1 x) (hR0 x) (hR1 x)
  let B (x : J) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
  let O (x : J) := (C x).disc.framing '' {p : StandardHandle |
    (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
  let B_inner (x : J) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
  have hf := fun x : J => hT x (hρ0 x) (hρ1 x) (hR0 x) (hR1 x) (le_max_left _ _) (min_le_left _ _)
  have hBsub (x : J) : B x ⊆ range (G.C x).disc.framing :=
    (image_subset_range _ _).trans (hf x).1
  have hBLF : LocallyFinite B := G.lf.subset hBsub
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hBcompact (x : J) : IsCompact (B x) :=
    ((hClosed x).preimage continuous_fst).isCompact.image (C x).disc.framing.continuous
  have hBinner_sub (x : J) : B_inner x ⊆ B x :=
    image_mono (fun p hp => (hInnerSub x p.1 hp).1)
  have hBinner_O (x : J) : B_inner x ⊆ O x :=
    image_mono (fun p hp => ⟨(hInnerSub x p.1 hp).2,(hInnerSub x p.1 hp).1⟩)
  have hBinnerLF : LocallyFinite B_inner := hBLF.subset hBinner_sub
  refine ⟨C, fun x => (G.C x).thinNormal_core_eq (hρ0 x) (hρ1 x) (hR0 x) (hR1 x),
    fun x => (hf x).1, fun x => (hf x).2.1,
    fun x y hxy => (hU hxy).mono (hf x).2.2.1 (hf y).2.2.1,
    hBLF, hBLF.isClosed_iUnion (fun x => (hBcompact x).isClosed), ?_, ?_, ?_,
    hBinner_sub,hBinnerLF,hBinnerLF.isClosed_iUnion (fun x =>
      (((hInnerClosed x).preimage continuous_fst).isCompact.image (C x).disc.framing.continuous).isClosed),?_,?_⟩
  · intro x
    exact (hf x).2.2.2.2.1.mono_right (fun _ h =>
      Or.inl (Or.inr (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy h)))
  · intro m
    exact ⟨disjoint_iUnion_right.mpr fun x => ((hf x).2.2.2.2.2.2.1 m).symm,
      disjoint_iUnion_right.mpr fun x => (((hf x).2.2.2.2.2.1 m).mono_right subset_union_right).symm⟩
  · intro k j
    apply disjoint_iUnion_right.mpr
    intro x
    have hNeckStage : (S1.t k).torusMap j '' cdx24Neck516Domain ⊆ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]
      exact ((image_mono (fun _ h => h.1 : cdx24Neck516Domain ⊆ modelPuncturedTorus4D)).trans
        (subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j)).trans subset_union_right
    by_cases h : k = x.1
    · subst k
      rw [disjoint_left]
      rintro z hz ⟨p,hp,rfl⟩
      by_cases hopen : (p.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp (hf x).2.2.2.1 ⟨p,⟨hopen,hp⟩,rfl⟩ (hNeckStage hz)
      · have hn : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun hlt => hopen (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hn⟩
        exact disjoint_left.mp (cdxSolUltra_actual_parBdry_disj_strictNeck (sep := sep) x x.1 j)
          ⟨q,((C x).disc.agrees_boundary q).symm⟩ hz
    · exact ((hf x).2.2.2.2.2.2.2.2.mono_right
        ((hNeckStage).trans (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 (Ne.symm h)))).symm
  · intro k
    apply disjoint_iUnion_right.mpr
    intro x
    by_cases h : k = x.1
    · subst k
      exact ((hf x).2.2.2.1.mono_left (hBinner_O x)).symm
    · exact ((hf x).2.2.2.2.2.2.2.2.mono (hBinner_sub x)
        (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 (Ne.symm h))).symm
  · exact disjoint_iUnion_left.mpr fun x =>
      hTz x (hρ0 x) (hρ1 x) (hR0 x) (hR1 x) (le_max_right _ _) (min_le_right _ _)

#print axioms cdxSolUltra_keptSource_fullBody_clear_closed
end Poincare4DModern.Core
