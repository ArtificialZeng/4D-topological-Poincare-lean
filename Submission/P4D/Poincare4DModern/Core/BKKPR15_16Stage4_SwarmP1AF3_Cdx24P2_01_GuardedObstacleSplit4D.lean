import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Any actual accumulated obstacle with a separated closed guard splits into a closed set
disjoint from the current torus and the two cap-boundary walls. The retained-base and
current-torus intersection conditions eliminate those two components from the cover. -/
theorem cdx24P2_exact_guarded_sweep_obstacle_split
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hpar : S1.isParTorus l j)
    {K_par K_ext : Set M} (hPar_cl : IsClosed K_par)
    (hPar_tor : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_par)
    (hK_cl : IsClosed K_ext)
    (hBase_sub : s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_ext)
    (hK_sub : K_ext ⊆ s24cStage1Obs Qv hLift S1 K_par)
    (hK_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
      s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
        ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D)
    (hK_tor : K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv K_par) :
    ∃ K_avoid : Set M, IsClosed K_avoid ∧
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid ∧
      K_ext = K_avoid ∪ v0AllCapBdy Qv := by
  let K_for : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (S1.T m.1).stage.toThickened.thickening
  let K_prev : Set M := ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D
  let Z_other := s24cLocalFillUnion S1 ∪ K_for ∪ K_prev
  have hKfor_cl : IsClosed K_for :=
    ((s24c_stage1_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
  have hKprev_cl : IsClosed K_prev :=
    isClosed_iUnion_of_finite fun j' =>
      (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t l).htor_cd j'.1).continuousOn.mono ((S1.t l).htor_dom j'.1))).isClosed
  have hZcl : IsClosed Z_other := ((s24cLocalFillUnion_isClosed S1).union hKfor_cl).union hKprev_cl
  have hZdisj : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) Z_other :=
    cdx24_parallelTorus_disj_sweep_other Qv hLift S1 hCL l j hpar
      (Z_foreign := K_for) (Z_prev := K_prev) subset_rfl subset_rfl
  obtain ⟨K_avoid₀, hAcl, hAdisj, hEq⟩ :=
    cdx24_accumulated_obstacle_split Qv hLift hFull hCr_sub S1 hClear l j (hZcl.union hPar_cl) (hZdisj.union_right hPar_tor)
  have hBaseEq : s24cBaseObs Qv K_par = s24cBaseObs Qv ∅ ∪ K_par := by
    simp [s24cBaseObs]
  have hSub : K_ext ⊆ s24cBaseObs Qv K_par ∪ Z_other := by
    intro y hy
    rcases hK_sub hy with (hb | hT) | hloc
    · exact Or.inl hb
    · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
      by_cases hml : m = l
      · subst m
        rw [S1.stage1_thickening_eq l] at hm
        rcases hm with hr | htor
        · rcases hK_ret ⟨hy, hr⟩ with (hb | hlf) | hp
          · exact Or.inl hb
          · exact Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hlf⟩)))
          · exact Or.inr (Or.inr hp)
        · rcases Set.mem_iUnion.mp htor with ⟨j', hj'⟩
          by_cases hj : j' = j
          · subst j'; exact Or.inl (hK_tor ⟨hy, hj'⟩)
          · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨j', hj⟩, hj'⟩))
      · exact Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))
    · exact Or.inr (Or.inl (Or.inl hloc))
  have hBdy_sub : v0AllCapBdy Qv ⊆ K_ext := by
    intro y hy
    apply hBase_sub
    left
    rw [hBaseEq, cdx24_baseObs_empty_split]
    exact Or.inl (Or.inr hy)
  refine ⟨K_ext ∩ K_avoid₀, hK_cl.inter hAcl,
    hAdisj.mono_right Set.inter_subset_right, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' := hSub hy
    rw [hBaseEq] at hy'
    have hsub' : y ∈ s24cBaseObs Qv ∅ ∪ (Z_other ∪ K_par) := by
      rcases hy' with (h | hp) | hz
      · exact Or.inl h
      · exact Or.inr (Or.inr hp)
      · exact Or.inr (Or.inl hz)
    rw [hEq] at hsub' 
    exact hsub'.elim (fun h => Or.inl ⟨hy, h⟩) Or.inr
  · rintro (h | h)
    · exact h.1
    · exact hBdy_sub h

end
#print axioms cdx24P2_exact_guarded_sweep_obstacle_split
end Poincare4DModern.Core
