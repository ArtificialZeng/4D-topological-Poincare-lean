import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03E_MixedEmptyBranch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_07D_ControlledSupplyFromDirectBranches4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
For a mixed actual selection, do not put the zero-puncture branches
through the positive-genus finger construction. Their original entire
cores and attaching frames can be kept, in pairwise disjoint rooms,
avoiding a prescribed closed dynamic positive-body/cap obstacle.
-/

set_option autoImplicit false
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


/-- All zero-puncture branches at once, including when there are
other branches with selected punctures. The global family need not
be finite. -/
theorem cdxSolUltra_simultaneous_emptyBranch_embedded
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (Z : Set M) (hZ : IsClosed Z)
    (hZcore : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (G.C x).disc.core) Z)
    (hZbdy : ∀ x, Sel.P x = ∅ → Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z) :
    let I := {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x = ∅}
    ∃ E : ∀ x : I, Extra05ESub25EmbeddedBody G x.1,
      Pairwise (Disjoint on fun x : I => Set.range (E x).C.disc.framing) ∧
      LocallyFinite (fun x : I => Set.range (E x).C.disc.framing) ∧
      (∀ x : I, Disjoint (Set.range (E x).C.disc.framing) Z) ∧
      (∀ x : I, ∀ u, (E x).C.disc.core u = (G.C x.1).disc.core u) ∧
      (∀ x : I, Disjoint ((E x).C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (v0AllCapBdy Qv)) := by
  classical
  intro I
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let Keep (x : I) : Set M := Set.range (G.C x.1).disc.core ∪ Set.range (extra05E_sub25_parBdry x.1).map
  have hCp (x : I) : IsCompact (Keep x) :=
    (isCompact_range (G.C x.1).disc.core.continuous).union
      (isCompact_range (extra05E_sub25_parBdry x.1).isEmbedding.continuous)
  have hNe (x : I) : (Keep x).Nonempty := ⟨_, Or.inr ⟨extra05E_baseAttPt, rfl⟩⟩
  have hLF : LocallyFinite Keep :=
    (G.lf.comp_injective (show Function.Injective (Subtype.val : I → _) from Subtype.val_injective)).subset
      fun x => union_subset (G.C x.1).disc.range_core_subset
        (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C x.1).disc.agrees_boundary q⟩)
  have hBdyT (x : I) : Set.range (extra05E_sub25_parBdry x.1).map ⊆
      (S1.T x.1.1).stage.toThickened.thickening := by
    rcases x with ⟨⟨k,⟨j | j,h⟩⟩,hx⟩
    · exact (S1.T k).stage.toThickened.basisA_subset j
    · exact (S1.T k).stage.toThickened.basisB_subset j
  have hCoreBdy (x y : I) (hne : x ≠ y) :
      Disjoint (Set.range (G.C x.1).disc.core) (Set.range (extra05E_sub25_parBdry y.1).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ hB
    by_cases h1 : (u : Euc 2) ∈ OpenD2
    · exact G.open_disj x.1 u h1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨y.1.1,hBdyT y hB⟩)))
    · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => h1 (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
      exact Set.disjoint_left.mp (s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) (Subtype.val_injective.ne hne))
        ⟨q, ((G.C x.1).disc.agrees_boundary q).symm⟩ hB
  have hPW : Pairwise (Disjoint on Keep) := by
    intro x y hne
    refine Disjoint.union_left (Disjoint.union_right ?_ (hCoreBdy x y hne))
      (Disjoint.union_right (hCoreBdy y x hne.symm).symm
        (s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) (Subtype.val_injective.ne hne)))
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,heq⟩
    exact Sel.pair_disj_off_P x.1 y.1 (Subtype.val_injective.ne hne) u v
      (by rw [x.2]; exact Finset.notMem_empty _) (by rw [y.2]; exact Finset.notMem_empty _) heq.symm
  obtain ⟨U,hUopen,hUSub,hUPW⟩ := exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost
    Keep hLF (fun x => (hCp x).isClosed) hNe hPW
  have hEach (x : I) : ∃ E : Extra05ESub25EmbeddedBody G x.1,
      Set.range E.C.disc.framing ⊆ U x ∧ Disjoint (Set.range E.C.disc.framing) Z ∧
      (∀ u, E.C.disc.core u = (G.C x.1).disc.core u) ∧
      Disjoint (E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (v0AllCapBdy Qv) := by
    have hCU : Disjoint (Set.range (G.C x.1).disc.core) (U x)ᶜ :=
      disjoint_left.mpr fun _ h hc => hc (hUSub x (Or.inl h))
    have hBU : Disjoint (Set.range (extra05E_sub25_parBdry x.1).map) (U x)ᶜ :=
      disjoint_left.mpr fun _ h hc => hc (hUSub x (Or.inr h))
    obtain ⟨E,hEZ,hCore,hOpen⟩ := cdxSolUltra_emptyBranch_embedded_avoiding_closed hFull probe hClear hExt
      Sel x.1 x.2 ((U x)ᶜ ∪ Z) ((hUopen x).isClosed_compl.union hZ)
      (hCU.union_right (hZcore x.1 x.2)) (hBU.union_right (hZbdy x.1 x.2))
    exact ⟨E,fun _ hy => by
      by_contra hn
      exact disjoint_left.mp hEZ hy (Or.inl hn),
      hEZ.mono_right subset_union_right,hCore,hOpen⟩
  choose E hEU hEZ hCore hOpen using hEach
  exact ⟨E,fun x y hne => (hUPW hne).mono (hEU x) (hEU y),
    (G.lf.comp_injective (show Function.Injective (Subtype.val : I → _) from Subtype.val_injective)).subset
      (fun x => (E x).hSub_G),hEZ,hCore,hOpen⟩

#print axioms cdxSolUltra_simultaneous_emptyBranch_embedded
end Poincare4DModern.Core
