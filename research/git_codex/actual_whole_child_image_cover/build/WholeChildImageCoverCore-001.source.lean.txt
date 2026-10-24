import WholeChildImageCoverTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualWholeChildImageCover
open Set Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

/-- Consume the two completed ORIGINAL geometric producers, using an overlapping compact inner disk. -/
theorem wholeChildImageCoverTarget_holds : wholeChildImageCoverTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  classical
  obtain ⟨η, hη, _hηR, nB, eB, LB, heB, hLB, hB⟩ :=
    ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget_holds T hT w
  let R : ℝ := FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K : Set ℂ := closedBall 0 (R-η/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKR : K ⊆ ball (0 : ℂ) R := by
    intro x hx
    rw [mem_ball_zero_iff]
    have hx' : ‖x‖ ≤ R-η/2 := mem_closedBall_zero_iff.mp hx
    linarith
  obtain ⟨nI, eI, LI, heI, hLI, hI⟩ :=
    ActualChildCompactPieceCover.childCompactPieceCoverTarget_holds T hT w K hK hKR
  let J := Fin nI ⊕ Fin nB
  let e₀ : J → ℂ → ieSet T (T.children 1 w).1 := Sum.elim eI eB
  let L₀ : J → Set ℂ := Sum.elim LI LB
  have he₀ (j : J) : ContMDiff IPlane JFour ∞ (e₀ j) := by
    cases j with
    | inl i => exact heI i
    | inr i => exact heB i
  have hL₀ (j : J) : IsCompact (L₀ j) := by
    cases j with
    | inl i => exact hLI i
    | inr i => exact hLB i
  have hc (z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :
      ∃ j : J, ∃ x ∈ L₀ j, e₀ j x = truncC3Map T w (Sum.inl z) := by
    by_cases hz : ‖(z : ℂ)‖ ≤ R-η/2
    · have hzK : (z : ℂ) ∈ K := mem_closedBall_zero_iff.mpr hz
      obtain ⟨i, x, hx, hix⟩ := hI (z : ℂ) hzK z.2
      exact ⟨Sum.inl i, x, hx, hix⟩
    · have hzB : R-η ≤ ‖(z : ℂ)‖ := by have := lt_of_not_ge hz; linarith
      obtain ⟨i, x, hx, hix⟩ := hB z hzB
      exact ⟨Sum.inr i, x, hx, hix⟩
  let E := Fintype.equivFin J
  let e : Fin (Fintype.card J) → ℂ → ieSet T (T.children 1 w).1 := fun i => e₀ (E.symm i)
  let L : Fin (Fintype.card J) → Set ℂ := fun i => L₀ (E.symm i)
  have hlabels (z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)) :
      ∃ i, ∃ x ∈ L i, e i x = truncC3Map T w (Sum.inl z) := by
    obtain ⟨j, x, hx, hjx⟩ := hc z
    refine ⟨E j, x, ?_, ?_⟩
    · simpa only [L, Equiv.symm_apply_apply] using hx
    · simpa only [e, Equiv.symm_apply_apply] using hjx
  refine ⟨Fintype.card J, e, L, (fun i => he₀ (E.symm i)), (fun i => hL₀ (E.symm i)), hlabels, ?_⟩
  rintro y ⟨z, rfl⟩
  obtain ⟨i, x, hx, hix⟩ := hlabels z
  exact mem_iUnion.mpr ⟨i, x, hx, hix⟩
end Poincare4D.ActualWholeChildImageCover
