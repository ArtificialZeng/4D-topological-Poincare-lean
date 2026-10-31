import VariablePushOffZeros

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGVariablePushOffCollisions
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGGlobalPushOff ActualSameGPushOffCells

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}
  {G : CompatiblePlumbingData cap S P} {D : SameGGlobalPushOffData G}
  {h : ℂ → ℂ} {δ : ℂ}

/-- Every nonzero small-normal collision has BOTH original sources in the
actual G.delta closed feet. In particular the opposite B-eta source needs
this full radius, not just cells.s. The primitive field is delta there. -/
theorem field_values_at_collision (A : VariableFieldConstraints D h δ)
    (η : ℂ) (hη : η ∈ ball (0 : ℂ) D.epsilon) (hn : η ≠ 0)
    (u : ℂ) (hu : u ∈ S) (z : ℂ) (hz : z ∈ S)
    (he : cap z = G.H (u,η)) : h u = δ ∧ h z = δ := by
  have hc : η ∈ ball (0 : ℂ) D.cells.epsilon :=
    ball_subset_ball D.epsilon_lt_cells.le hη
  obtain ⟨i,(⟨hU,hZ⟩|⟨hU,hZ⟩)⟩ := (D.global_collision η hη hn u hu z hz).mp he
  · constructor
    · rw [hU]
      exact A.left_constant i (leftOffset G i η)
        (ball_subset_closedBall (ball_subset_ball D.cells.s_lt_delta.le
          (D.cells.left_offset_small i η hc)))
    · rw [hZ]
      exact A.right_constant i ((G.jets.left i).change.B η)
        (ball_subset_closedBall (D.cells.left_opposite_small i η hc))
  · constructor
    · rw [hU]
      exact A.right_constant i (rightOffset G i η)
        (ball_subset_closedBall (ball_subset_ball D.cells.s_lt_delta.le
          (D.cells.right_offset_small i η hc)))
    · rw [hZ]
      exact A.left_constant i ((G.jets.right i).change.B η)
        (ball_subset_closedBall (D.cells.right_opposite_small i η hc))

/-- Exact physical equality: zero field values contribute only the genuine
diagonal; every nonzero value is forced to the fixed delta on its feet. -/
theorem variable_collision_iff_fixed (A : VariableFieldConstraints D h δ)
    (z : ℂ) (hz : z ∈ S) (u : ℂ) (hu : u ∈ S) :
    cap z = fieldPush G h u ↔
      (z = u ∧ h u = 0) ∨ (z,u) ∈ globalSourceHits G δ := by
  constructor
  · intro he
    by_cases h0 : h u = 0
    · have he0 : cap z = cap u := by
        simpa only [fieldPush,h0,G.zero u (G.source_sub hu)] using he
      exact Or.inl ⟨zero_source_original_unique A u ⟨hu,h0⟩ z hz he0,h0⟩
    · have hδ := (field_values_at_collision A (h u) (A.field_small u hu) h0 u hu z hz he).1
      exact Or.inr ⟨hz,hu,by simpa only [fieldPush,hδ] using he⟩
  · rintro (⟨hzu,h0⟩|hp)
    · rw [hzu]
      change cap u = G.H (u,h u)
      rw [h0,G.zero u (G.source_sub hu)]
    · have hv := (field_values_at_collision A δ A.delta_small A.delta_nonzero u hu z hz hp.2.2).1
      simpa only [fieldPush,hv] using hp.2.2

theorem variable_collision_iff (A : VariableFieldConstraints D h δ)
    (z : ℂ) (hz : z ∈ S) (u : ℂ) (hu : u ∈ S) :
    cap z = fieldPush G h u ↔
      (z = u ∧ h u = 0) ∨ (z,u) ∈ range (indexedSourcePair G δ) := by
  simpa only [D.source_pairs δ A.delta_small A.delta_nonzero] using
    variable_collision_iff_fixed A z hz u hu

theorem variable_source_exact_fixed (A : VariableFieldConstraints D h δ) :
    variableSourceHits G h = diagonalZeros S h ∪ globalSourceHits G δ := by
  ext p
  constructor
  · intro hp
    rcases (variable_collision_iff_fixed A p.1 hp.1 p.2 hp.2.1).mp hp.2.2 with ⟨he,h0⟩|hf
    · exact Or.inl ⟨p.2,⟨hp.2.1,h0⟩,Prod.ext he.symm rfl⟩
    · exact Or.inr hf
  · rintro (⟨z,hz,rfl⟩|hp)
    · refine ⟨hz.1,hz.1,?_⟩
      change cap z = G.H (z,h z)
      rw [hz.2,G.zero z (G.source_sub hz.1)]
    · exact ⟨hp.1,hp.2.1,(variable_collision_iff_fixed A p.1 hp.1 p.2 hp.2.1).mpr (Or.inr hp)⟩

theorem variable_source_exact (A : VariableFieldConstraints D h δ) :
    variableSourceHits G h = diagonalZeros S h ∪ range (indexedSourcePair G δ) := by
  rw [variable_source_exact_fixed A,D.source_pairs δ A.delta_small A.delta_nonzero]

theorem variable_source_disjoint_fixed (A : VariableFieldConstraints D h δ) :
    Disjoint (diagonalZeros S h) (globalSourceHits G δ) := by
  apply disjoint_left.mpr
  rintro p ⟨z,hz,rfl⟩ hp
  have hδ := (field_values_at_collision A δ A.delta_small A.delta_nonzero
    z hp.2.1 z hp.1 hp.2.2).1
  exact A.delta_nonzero (hδ.symm.trans hz.2)

theorem variable_source_disjoint (A : VariableFieldConstraints D h δ) :
    Disjoint (diagonalZeros S h) (range (indexedSourcePair G δ)) := by
  rw [← D.source_pairs δ A.delta_small A.delta_nonzero]
  exact variable_source_disjoint_fixed A

/-- This image is the actual original zero source set, without extra sheets. -/
theorem fst_diagonalZeros (h : ℂ → ℂ) (S : Set ℂ) :
    Prod.fst '' diagonalZeros S h = zeroSource S h := by
  ext z
  constructor
  · rintro ⟨p,⟨u,hu,rfl⟩,rfl⟩
    exact hu
  · intro hz
    exact ⟨(z,z),⟨z,hz,rfl⟩,rfl⟩

theorem variable_physical_exact (A : VariableFieldConstraints D h δ) :
    variablePhysicalHits G h = cap '' zeroSource S h ∪ globalPhysicalHits G δ := by
  unfold variablePhysicalHits globalPhysicalHits
  rw [variable_source_exact_fixed A,image_union,image_union,fst_diagonalZeros]

/-- True physical separation, using the entire-cap fixed-delta collision
classification to put a would-be zero source in the opposite G.delta foot. -/
theorem variable_physical_disjoint (A : VariableFieldConstraints D h δ) :
    Disjoint (cap '' zeroSource S h) (globalPhysicalHits G δ) := by
  apply disjoint_left.mpr
  rintro x ⟨z,hz,rfl⟩ hp
  rcases hp with ⟨w,⟨q,hq,hqw⟩,hw⟩
  subst w
  have he : cap z = G.H (q.2,δ) := hw.symm.trans hq.2.2
  have hδ := (field_values_at_collision A δ A.delta_small A.delta_nonzero
    q.2 hq.2.1 z hz.1 he).2
  exact A.delta_nonzero (hδ.symm.trans hz.2)

end Poincare4D.ActualSameGVariablePushOffCollisions
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.field_values_at_collision
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_collision_iff
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_exact
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_source_disjoint
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_exact
#print axioms Poincare4D.ActualSameGVariablePushOffCollisions.variable_physical_disjoint
