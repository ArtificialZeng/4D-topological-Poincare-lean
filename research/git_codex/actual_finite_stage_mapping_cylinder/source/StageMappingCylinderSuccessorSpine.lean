import StageMappingCylinderGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine

theorem stageMap_spine (T : LevelTree) {N M : ℕ} (h : N ≤ M) :
    MapsTo (stageMap T h) (connectingSpine T N) (connectingSpine T M) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,hp,rfl⟩ := mem_iUnion.mp hx
    exact Or.inl (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd.trans h,
      mem_iUnion.mpr ⟨v,p,hp,rfl⟩⟩⟩)
  · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
    obtain ⟨w,p,rfl⟩ := mem_iUnion.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd.trans h,
      mem_iUnion.mpr ⟨w,p,rfl⟩⟩⟩)

/-- The next original spine adds precisely the original new child cores and the
original connecting mapping cylinders. This is equality of subsets in the SAME
Stage, not a new combinatorial spine or an assumed equivalence. -/
theorem successor_spine (T : LevelTree) (N : ℕ) :
    connectingSpine T (N+1) =
      stageMap T (Nat.le_succ N) '' connectingSpine T N ∪
      ((⋃ w : Vertex T (N+1),
          stageBlock T (N+1) (N+1) le_rfl w '' range (FiniteKinkCore.coreDisk (T.sign (N+1) w))) ∪
       (⋃ w : Vertex T (N+1),range (stageConnector T (N+1) N le_rfl w))) := by
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
      obtain ⟨v,p,hp,rfl⟩ := mem_iUnion.mp hx
      by_cases he : d = N+1
      · subst d
        exact Or.inr (Or.inl (mem_iUnion.mpr ⟨v,p,hp,rfl⟩))
      · have hd' : d ≤ N := by omega
        apply Or.inl
        refine ⟨stageBlock T N d hd' v p,?_,rfl⟩
        exact Or.inl (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd',mem_iUnion.mpr ⟨v,p,hp,rfl⟩⟩⟩)
    · obtain ⟨d,hx⟩ := mem_iUnion.mp hx
      obtain ⟨hd,hx⟩ := mem_iUnion.mp hx
      obtain ⟨w,p,rfl⟩ := mem_iUnion.mp hx
      by_cases he : d = N
      · subst d
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨w,p,rfl⟩))
      · have hd' : d+1 ≤ N := by omega
        apply Or.inl
        refine ⟨stageConnector T N d hd' w p,?_,rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd',mem_iUnion.mpr ⟨w,p,rfl⟩⟩⟩)
  · rintro (⟨y,hy,rfl⟩ | hx | hx)
    · exact stageMap_spine T (Nat.le_succ N) hy
    · obtain ⟨w,p,hp,rfl⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨N+1,mem_iUnion.mpr ⟨le_rfl,mem_iUnion.mpr ⟨w,p,hp,rfl⟩⟩⟩)
    · obtain ⟨w,p,rfl⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨N,mem_iUnion.mpr ⟨le_rfl,mem_iUnion.mpr ⟨w,p,rfl⟩⟩⟩)

end Poincare4D.ActualFiniteStageMappingCylinder

#print axioms Poincare4D.ActualFiniteStageMappingCylinder.successor_spine
