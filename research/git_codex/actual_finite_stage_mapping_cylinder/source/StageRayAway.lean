import StageSpineSeam

/-! Saturation of the literal connecting spine and positive-time avoidance by
our actual globally pasted ray. No saturation/avoidance input is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder
open ActualGlobalPortRay ActualStageConnectingSpine ActualKinkyBlockMappingCylinder
open ActualAttachingCoreNDR CoreFramedTubeBridge
open ActualMultiportCoreNDR (allPortSpine)

theorem connectorIn_mem_expanded {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (q : Connector sign m k) : connectorIn sign m k q ∈ allPortSpine sign := by
  obtain ⟨q,rfl⟩ := Quot.exists_rep q
  rcases q with ⟨z,t⟩ | c
  · change connectorIn sign m k (mappingCylinderProduct _ (z,t)) ∈ _
    rw [connectorIn_product]
    refine Or.inr ⟨k,FiniteOuterCoordinates.circleCoordinate m z,t,?_⟩
    have hbase : explicitAttachMap sign (fun _ => m) k (z,GlobalPlumbingCore.normalZero) =
        ExplicitFiniteGeneratorTubes.tube sign k
          (FiniteOuterCoordinates.circleCoordinate m z,ExplicitFiniteGeneratorTubes.center sign k) := by
      change ExplicitFiniteGeneratorTubes.tube sign k
        (FiniteOuterCoordinates.torusCoordinates m _ _ (z,GlobalPlumbingCore.normalZero)) = _
      rw [FiniteOuterCoordinates.torusCoordinates_core]
      rfl
    rw [hbase]
    rfl
  · exact Or.inl c.property

variable (T : LevelTree) (N : ℕ)

theorem spine_has_local_witness (x : Stage T N) (hx : x ∈ connectingSpine T N) :
    ∃ (d : ℕ) (hd : d ≤ N) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)),
      p ∈ localSpine T N d v ∧ stageBlock T N d hd v p = x := by
  classical
  rcases hx with hc | hc
  · obtain ⟨d,hc⟩ := mem_iUnion.mp hc
    obtain ⟨hd,hc⟩ := mem_iUnion.mp hc
    obtain ⟨v,p,hp,hpx⟩ := mem_iUnion.mp hc
    refine ⟨d,hd,v,p,?_,hpx⟩
    by_cases h : d < N
    · rw [localSpine,ite_eq_left h]
      exact Or.inl hp
    · rw [localSpine,ite_eq_right h]
      exact hp
  · obtain ⟨d,hc⟩ := mem_iUnion.mp hc
    obtain ⟨hd,hc⟩ := mem_iUnion.mp hc
    obtain ⟨w,q,rfl⟩ := mem_iUnion.mp hc
    refine ⟨d,(Nat.le_succ d).trans hd,(T.children d w).1,
      connectorIn (T.sign d (T.children d w).1) (T.kinkCount (d+1) w) (T.children d w).2 q,?_,rfl⟩
    simpa only [localSpine,ite_eq_left (Nat.lt_of_succ_le hd)] using
      connectorIn_mem_expanded (T.sign d (T.children d w).1) (T.kinkCount (d+1) w) (T.children d w).2 q

theorem stageBlock_mem_spine_iff (d : ℕ) (hd : d ≤ N) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    stageBlock T N d hd v p ∈ connectingSpine T N ↔ p ∈ localSpine T N d v := by
  constructor
  · intro hp
    obtain ⟨e,he,w,q,hq,hqp⟩ := spine_has_local_witness T N _ hp
    exact (localSpine_transport T N he hd w v q p hqp).mp hq
  · exact localSpine_mem T N d hd v p

theorem localRay_away (d : ℕ) (v : Vertex T d) (a : LocalBoundary T N d v)
    (t : I) (ht : t ≠ 0) : localRay T N d v (a,t) ∉ localSpine T N d v := by
  classical
  have hpos : (0:ℝ) < t := lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
  by_cases h : d < N
  · simp only [localRay,dite_eq_left h,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      localSpine,ite_eq_left h]
    exact globalRay_away (T.sign d v) (radii (T.sign d v)).W (radii (T.sign d v)).R
      (radii (T.sign d v)).scope (radii (T.sign d v)).inner (radii (T.sign d v)).outer
      (cutLift T N d v h a) ⟨t.val,hpos,t.property.2⟩
  · simp only [localRay,dite_eq_right h,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      localSpine,ite_eq_right h]
    obtain ⟨s,_,hs⟩ := blockRay_positive (T.sign d v) (positiveLift T N d v h a) t ht
    rw [←hs]
    exact positiveRay_away (T.sign d v) _

theorem actualRay_away (a : PositiveBoundary T N) (t : I) (ht : t ≠ 0) :
    actualRay T N (a,t) ∉ connectingSpine T N := by
  have ha : a ∈ ⋃ i : BlockIndex T N, piece T N i := by rw [piece_cover]; trivial
  obtain ⟨i,b,hb⟩ := mem_iUnion.mp ha
  rw [←hb,actualRay_local]
  change stageBlock T N i.1 (Nat.le_of_lt_succ i.1.isLt) i.2 (localRay T N i.1 i.2 (b,t)) ∉ _
  rw [stageBlock_mem_spine_iff]
  exact localRay_away T N i.1 i.2 b t ht

end Poincare4D.ActualFiniteStageRays

#print axioms Poincare4D.ActualFiniteStageRays.stageBlock_mem_spine_iff
#print axioms Poincare4D.ActualFiniteStageRays.actualRay_away
