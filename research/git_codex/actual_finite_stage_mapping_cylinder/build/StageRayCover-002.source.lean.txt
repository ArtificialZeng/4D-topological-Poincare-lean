import StageRaySeam

/-! Every original finite Stage point off the literal connecting spine is
reached at a positive time by the actual globally pasted ray. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam
open ActualGlobalPortRay ActualStageConnectingSpine ActualKinkyBlockMappingCylinder
open ActualStagePositiveBlockCoverNext
variable (T : LevelTree) (N : ℕ)

def localSpine (d : ℕ) (v : Vertex T d) : Set (FiniteKinkPlumbing.Space (T.sign d v)) :=
  if d < N then ActualMultiportCoreNDR.allPortSpine (T.sign d v)
  else range (FiniteKinkCore.coreDisk (T.sign d v))

theorem localSpine_mem (d : ℕ) (hd : d ≤ N) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) (hp : p ∈ localSpine T N d v) :
    stageBlock T N d hd v p ∈ connectingSpine T N := by
  classical
  by_cases h : d < N
  · exact expandedSpine_mem_spine T N d (Nat.succ_le_of_lt h) v p
      (by simpa only [localSpine,ite_eq_left h] using hp)
  · exact blockCore_mem_spine T N d hd v p
      (by simpa only [localSpine,ite_eq_right h] using hp)

def cutToLocal (d : ℕ) (v : Vertex T d) (h : d < N) (b : Cut (T.sign d v)) : LocalBoundary T N d v :=
  ⟨b.val.val,by
    simp only [localPositivePiece,ite_eq_left h]
    exact ⟨b.val,b.property,rfl⟩⟩

def positiveToLocal (d : ℕ) (v : Vertex T d) (h : ¬d < N)
    (b : ActualReembeddingContract.PositiveBoundary (T.sign d v)) : LocalBoundary T N d v :=
  ⟨b.val,by simpa only [localPositivePiece,ite_eq_right h] using b.property⟩

theorem localRay_cut (d : ℕ) (v : Vertex T d) (h : d < N) (b : Cut (T.sign d v)) (t : I) :
    localRay T N d v (cutToLocal T N d v h b,t) =
    globalRay (T.sign d v) (radii (T.sign d v)).W (radii (T.sign d v)).R
      (radii (T.sign d v)).scope (radii (T.sign d v)).inner (radii (T.sign d v)).outer (b,t) := by
  classical
  simp only [localRay,dite_eq_left h,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  rfl

theorem localRay_positive (d : ℕ) (v : Vertex T d) (h : ¬d < N)
    (b : ActualReembeddingContract.PositiveBoundary (T.sign d v)) (t : I) :
    localRay T N d v (positiveToLocal T N d v h b,t) = blockRay (T.sign d v) (b,t) := by
  classical
  simp only [localRay,dite_eq_right h,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  rfl

theorem localRay_cover (d : ℕ) (v : Vertex T d) (x : FiniteKinkPlumbing.Space (T.sign d v))
    (hx : x ∉ localSpine T N d v) :
    ∃ (a : LocalBoundary T N d v) (t : I), t ≠ 0 ∧ localRay T N d v (a,t) = x := by
  classical
  by_cases h : d < N
  · have hx' : x ∉ ActualMultiportCoreNDR.allPortSpine (T.sign d v) :=
      by simpa only [localSpine,ite_eq_left h] using hx
    obtain ⟨b,t,ht⟩ := globalRay_cover (T.sign d v) (radii (T.sign d v)).W
      (radii (T.sign d v)).R (radii (T.sign d v)).scope
      (radii (T.sign d v)).inner (radii (T.sign d v)).outer x hx'
    refine ⟨cutToLocal T N d v h b,PortPositiveRetimingProof.toUnit t,?_,?_⟩
    · intro he
      have hz : t.val = 0 := congrArg Subtype.val he
      exact t.property.1.ne' hz
    · rw [localRay_cut]
      exact ht
  · have hx' : x ∉ range (FiniteKinkCore.coreDisk (T.sign d v)) :=
      by simpa only [localSpine,ite_eq_right h] using hx
    obtain ⟨⟨b,t⟩,ht⟩ := positiveRay_cover (T.sign d v) x hx'
    refine ⟨positiveToLocal T N d v h b,ActualPlumbingMappingCylinder.unitTime t,?_,?_⟩
    · intro he
      have hz : t.val = 0 := congrArg Subtype.val he
      exact t.property.1.ne' hz
    · rw [localRay_positive]
      exact ht

theorem actualRay_cover (x : Stage T N) (hx : x ∉ connectingSpine T N) :
    ∃ (a : PositiveBoundary T N) (t : I), t ≠ 0 ∧ actualRay T N (a,t) = x := by
  obtain ⟨d,hd,v,p,hp⟩ := exists_block T N x
  have hloc : p ∉ localSpine T N d v := fun h => hx (hp ▸ localSpine_mem T N d hd v p h)
  obtain ⟨a,t,ht,ha⟩ := localRay_cover T N d v p hloc
  let i : BlockIndex T N := ⟨⟨d,Nat.lt_succ_of_le hd⟩,v⟩
  refine ⟨indexIn T N i a,t,ht,?_⟩
  rw [actualRay_local]
  change stageBlock T N d hd v (localRay T N d v (a,t)) = x
  rw [ha,hp]

end Poincare4D.ActualFiniteStageRays

#print axioms Poincare4D.ActualFiniteStageRays.actualRay_cover
