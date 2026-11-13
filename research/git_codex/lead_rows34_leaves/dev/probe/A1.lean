import R34Transfer
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion homeomorph)

theorem core_pushforward (T : LevelTree) (d : Fin 2) (v : Vertex T d.val)
    (x : BlockUnion T) (hx : x ∈ ThreeStageMeridian.coreImage T d.val v) :
    compare T x ∈ Subtype.val '' lowerSpine (carriedSpines T 2) 1 := by
  obtain ⟨_,⟨z,rfl⟩,rfl⟩ := hx
  refine ⟨blockIn T 2 d.val (by omega) v (FiniteKinkCore.coreDisk (T.sign d.val v) z),
    Or.inl (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨v,z,rfl⟩⟩),?_⟩
  exact (compare_block T d.val v _).symm

theorem spine_pushforward (T : LevelTree) :
    compare T '' ThreeStageMeridian.lowSpine T =
      Subtype.val '' lowerSpine (carriedSpines T 2) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,(hx | hx) | hx,rfl⟩
    · obtain ⟨u,hu⟩ := mem_iUnion.mp hx
      exact core_pushforward T ⟨0,by decide⟩ u x hu
    · obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      exact core_pushforward T ⟨1,by decide⟩ v x hv
    · obtain ⟨w,⟨⟨t,z⟩,rfl⟩⟩ := mem_iUnion.mp hx
      obtain ⟨z',hz⟩ := attach_congr (T.sign 0 (T.children 0 w).1) (T.children 0 w).2
        (T.kinkCount 1 w) (childCount T 0 (T.children 0 w))
        (by unfold childCount; rw [Equiv.symm_apply_apply]) z
      refine ⟨blockIn T 2 0 (by omega) (T.children 0 w).1
        (connecting (carriedSpines T 2) ⟨0,by decide⟩ (T.children 0 w) (z',unitInterval.symm t)),
        Or.inr (mem_iUnion.mpr ⟨⟨0,by decide⟩,mem_iUnion.mpr ⟨T.children 0 w,(z',unitInterval.symm t),rfl⟩⟩),?_⟩
      change nodeBlock T 0 (T.children 0 w).1 _ = compare T
        (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 0 _ _)
      rw [compare_block,connecting_track,unitInterval.symm_symm]
      exact congrArg (fun q => nodeBlock T 0 (T.children 0 w).1
        (FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1) (t,q))) hz.symm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp y.property
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hd
    let x := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T d.val v p
    have he : compare T x = y.val := (compare_block T d.val v p).trans hp
    exact ⟨x,spine_pullback T x y hy he,he⟩

theorem rootSpine_pushforward (T : LevelTree) :
    compare T '' ThreeStageMeridian.coreImage T 0 (rootVertex T) =
      Subtype.val '' lowerSpine (carriedSpines T 2) 0 := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩
    refine ⟨blockIn T 2 0 (by omega) (rootVertex T) (FiniteKinkCore.coreDisk _ z),
      Or.inl (mem_iUnion.mpr ⟨⟨0,by decide⟩,mem_iUnion.mpr ⟨rootVertex T,z,rfl⟩⟩),?_⟩
    exact (compare_block T 0 (rootVertex T) _).symm
  · rintro _ ⟨y,hy,rfl⟩
    rcases hy with hy | hy
    · obtain ⟨d,hd⟩ := mem_iUnion.mp hy
      obtain ⟨v,z,rfl⟩ := mem_iUnion.mp hd
      have hd0 : d = 0 := Fin.eq_zero d
      subst d
      have hv := rootVertex_unique T v
      subst v
      exact ⟨_,⟨_,mem_range_self z,rfl⟩,compare_block T 0 (rootVertex T) _⟩
    · obtain ⟨d,-⟩ := mem_iUnion.mp hy
      exact Fin.elim0 d
end Poincare4D.Thm51Rows34
