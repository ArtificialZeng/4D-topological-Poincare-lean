import PositiveCylinderPieceCover
import PositiveCylinderFiniteUnion
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)

/-- The whole ORIGINAL positive-time cylinder: closed local and outside arcs,
all signs and both angular junctions. Only original data and epsilon remain. -/
theorem positiveTimeCylinderCoverTarget_holds : positiveTimeCylinderCoverTarget := by
  intro T w ε hε
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let s := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let B : Option (Fin 3) → Set ℂ := fun j => match j with
    | none => paramRect ε (1/2) 1
    | some p => pieceSet ε s p
  let A : Option (Fin 3) → Set (ieSet T (T.children 1 w).1) := fun j => paramTrack T w '' B j
  have hA : ∀ j, ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      A j ⊆ ⋃ i, e i '' L i := by
    intro j
    cases j with
    | none =>
      obtain ⟨n,e,L,he,hL,hc⟩ := outside_compact_cover T w ε hε
      refine ⟨n,e,L,he,hL,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hc x hx
    | some p =>
      obtain ⟨n,e,L,he,hL,hc⟩ := piece_compact_cover T w ε hε p
      refine ⟨n,e,L,he,hL,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hc x hx
  obtain ⟨n,e,L,he,hL,hcover⟩ := finite_covers_union (ieSet T (T.children 1 w).1) A hA
  refine ⟨n,e,L,he,hL,?_⟩
  intro t ht hc y
  let θ := FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w) y
  let τ := ((AddCircle.equivIco (1:ℝ) 0) θ : ℝ)
  have hτ : τ ∈ Icc (0:ℝ) 1 := by
    have h := ((AddCircle.equivIco (1:ℝ) 0) θ).2
    exact ⟨h.1,by simpa using h.2.le⟩
  have hcircle : circleAt T w τ = y := by
    unfold circleAt
    have heq : (τ : DifferentialGeometry.Topology.loopCircle) = θ := AddCircle.coe_equivIco
    rw [heq]
    exact Homeomorph.symm_apply_apply _ y
  let z : ℂ := ⟨(t:ℝ),τ⟩
  have hz : paramTrack T w z = truncC3Map T w (Sum.inr ⟨(t,y),hc⟩) := by
    rw [paramTrack_eq T w z t.2 hc]
    change truncC3Map T w (Sum.inr ⟨(t,circleAt T w τ),hc⟩) = _
    rw [hcircle]
  apply hcover
  by_cases hlocal : τ ≤ 1/2
  · obtain ⟨p,hp⟩ := exists_piece s τ
    refine mem_iUnion.mpr ⟨some p,z,?_,hz⟩
    exact ⟨⟨⟨ht,hc⟩,hτ.1,hlocal⟩,hp⟩
  · refine mem_iUnion.mpr ⟨none,z,?_,hz⟩
    exact ⟨⟨ht,hc⟩,(not_le.mp hlocal).le,hτ.2⟩
end Poincare4D.ActualPositiveTimeCylinderCover
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.positiveTimeCylinderCoverTarget_holds
