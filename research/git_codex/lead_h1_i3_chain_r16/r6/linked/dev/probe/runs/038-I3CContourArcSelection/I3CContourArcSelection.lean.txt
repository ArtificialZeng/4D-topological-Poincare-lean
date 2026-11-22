import I3CContourArcOrder

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology Section10Skeleton OriginalCountableMorseDecomposition
open ProperCobordism NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {X : Set (W U)} {N : NeatFrontier U X} {B : Set (W U)} {n : ℕ}

private theorem contours_are_disjoint {f : Disk 2 → W U} :
    Pairwise (fun C D : contourComponents N f => Disjoint C.val D.val) := by
  intro C D hCD
  obtain ⟨x,hx,hC⟩ := C.property
  obtain ⟨y,hy,hD⟩ := D.property
  rw [disjoint_left,hC,hD]
  intro z hzx hzy
  apply hCD
  apply Subtype.ext
  rw [hC,hD]
  exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm

/-- Select a cap from a disk with at least one contour and no component
contained wholly in the open disk. All reads are those of the given state. -/
theorem actual_crosscut_selection_of_boundary_arcs (S : ExchangeState B n N) (i : Fin S.geometry.presentation.count)
    (hZ : (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty)
    (hBoundary : ∀ C : contourComponents N (S.geometry.disk i).read, ¬ C.val ⊆ cutBall)
    (hArc : ∀ p ∈ diskFrontierPreimage N (S.geometry.disk i).read, p ∈ cutCircle →
      ∃ α : unitInterval → Disk 2, IsEmbedding α ∧
        range α = connectedComponentIn (diskFrontierPreimage N (S.geometry.disk i).read) p ∧
        α 0 ∈ cutCircle ∧ α 1 ∈ cutCircle ∧
        ∀ t, t ≠ 0 → t ≠ 1 → α t ∈ cutBall) :
    Nonempty (BoundaryCut S.geometry) := by
  classical
  let E := S.geometry
  let L := diskFrontierPreimage N (E.disk i).read
  let T := contourComponents N (E.disk i).read
  let _ : Finite E.Components := S.finite_contours
  let _ : Finite T := Finite.of_injective (fun C : T => (⟨i,C⟩ : E.Components))
    (fun C D h => by cases h; rfl)
  let _ : Fintype T := Fintype.ofFinite T
  have hArcs (C : T) :
      ∃ A : UpperCutArc actualUpperEdge, range A.curve = C.val := by
    obtain ⟨p,hp,hC⟩ := C.property
    obtain ⟨z,hzC,hzB⟩ := Set.not_subset.mp (hBoundary C)
    have hzComp : z ∈ connectedComponentIn L p := hC ▸ hzC
    have hz := connectedComponentIn_subset L p hzComp
    have hzS : z ∈ cutCircle := by
      apply mem_sphere_zero_iff_norm.mpr
      exact le_antisymm (mem_closedBall_zero_iff.mp hz.1)
        (le_of_not_gt fun h => hzB (mem_ball_zero_iff.mpr h))
    obtain ⟨α,hα,hαR,hα0,hα1,hαI⟩ :=
      hArc z hz hzS
    have hRange : range α = C.val := hαR.trans ((connectedComponentIn_eq hzComp).symm.trans hC.symm)
    obtain ⟨A,hA⟩ := order_actual_contour_arc (E.boundary i) hα
      (hRange.symm ▸ (hC.symm ▸ connectedComponentIn_subset L p)) hα0 hα1 hαI
    exact ⟨A,hA.trans hRange⟩
  choose A hA using hArcs
  let e := Fintype.equivFin T
  let C (j : Fin (Fintype.card T)) := A (e.symm j)
  obtain ⟨p,hp⟩ := hZ
  let t₀ : T := ⟨_,p,hp,rfl⟩
  have hk : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨t₀⟩
  apply boundaryCut_of_complete_arcs E i hk C
  · intro j l h
    change Disjoint (range (A (e.symm j)).curve) (range (A (e.symm l)).curve)
    rw [hA,hA]
    exact contours_are_disjoint (fun he => h (e.symm.injective he))
  · apply Subset.antisymm
    · intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      change z ∈ range (A (e.symm j)).curve at hj
      rw [hA] at hj
      obtain ⟨x,_,h⟩ := (e.symm j).property
      exact connectedComponentIn_subset L x (h ▸ hj)
    · intro z hz
      let t : T := ⟨_,z,hz,rfl⟩
      refine mem_iUnion.mpr ⟨e t,?_⟩
      change z ∈ range (A (e.symm (e t))).curve
      rw [e.symm_apply_apply,hA]
      exact mem_connectedComponentIn hz

end Poincare4D.H1.Handle.I3C
