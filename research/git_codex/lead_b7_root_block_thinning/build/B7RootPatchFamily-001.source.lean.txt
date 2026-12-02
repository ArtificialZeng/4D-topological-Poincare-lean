import B7RootBoundary

/-! Transport the simultaneous expanded supports to the same original root boundary. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
namespace Poincare4D.B7Thinning
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (rootMark)
open PlacementContract (negativeFace positiveFace)
open SmoothStageLead SeamCompression B7BBranch

private def rootIndex (Q : LevelTree) (k : RootPort Q) : B7Parent.RootSeam Q 3 :=
  ⟨rootSeam Q k, rfl⟩

private theorem rootIndex_injective (Q : LevelTree) : Function.Injective (rootIndex Q) := by
  intro i j he
  have hs := congrArg (fun x : B7Parent.RootSeam Q 3 => seamPort x.val) he
  simp only [rootIndex, seamPort_theorem42RootSeam] at hs
  exact Fin.ext (congrArg (fun a : PortIndex Q 0 => a.2.val) hs)

private def rootRadii {Q : LevelTree} {B : StageBase Q 3} (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val) :
    {R : RootPort Q → ℝ //
      (∀ k, (rootSeam Q k).delta < R k ∧ R k < (rootSeam Q k).delta + (C (rootIndex Q k)).ε ∧
        Disjoint (B7Parent.closedImage (C (rootIndex Q k)) (R k)) (range (rootMark Q 3))) ∧
      Pairwise (fun i j => Disjoint (B7Parent.closedImage (C (rootIndex Q i)) (R i))
        (B7Parent.closedImage (C (rootIndex Q j)) (R j)))} := by
  let h := B7Parent.exists_simultaneous_expanded_parentPatches C
  let η := h.choose
  have he := h.choose_spec
  refine ⟨fun k => (rootSeam Q k).delta + η (rootIndex Q k), ?_, ?_⟩
  · intro k
    obtain ⟨hp,hlt,hd,-⟩ := he.1 (rootIndex Q k)
    change η (rootIndex Q k) < (C (rootIndex Q k)).ε at hlt
    refine ⟨lt_add_of_pos_right _ hp, by linarith, hd⟩
  · intro i j hn
    exact he.2 (fun he => hn (rootIndex_injective Q he))

/-- The actual disjoint one-port homeomorphisms on the common original root boundary. -/
structure RootTiles (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
    (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) where
  support : RootPort Q → Set (unitInterval × RootBoundary Q)
  move : RootPort Q → (unitInterval × RootBoundary Q) ≃ₜ (unitInterval × RootBoundary Q)
  disjoint : Pairwise (fun i j => Disjoint (support i) (support j))
  outside : ∀ k p, p ∉ support k → move k p = p
  strict_positive : ∀ k p, p ∈ support k →
    p.2.val ∈ positiveFace (RootSign Q) \ negativeFace (RootSign Q)
  time : ∀ k p, (move k p).1 = p.1
  zero : ∀ k b, move k (0,b) = (0,b)
  mark_mem : ∀ u k p, (u,positiveIn Q (rootAttach Q k p)) ∈ support k
  mark : ∀ k p, move k (1,positiveIn Q (rootAttach Q k p)) =
    (1,positiveIn Q (rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)))
  normal_zero : ∀ u k p, (p.2 : ℂ) = 0 → move k (u,positiveIn Q (rootAttach Q k p)) =
    (u,positiveIn Q (rootAttach Q k p))

def rootTiles {Q : LevelTree} {B : StageBase Q 3} (C : ∀ i : B7Parent.RootSeam Q 3, SeamCollar B i.val)
    (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) :
    RootTiles Q lam hp hl := by
  let rad := rootRadii C
  let R := rad.val
  have hR (k : RootPort Q) := (rad.property.1 k).1
  have hr (k : RootPort Q) := (rad.property.1 k).2.1
  let K (k : RootPort Q) : Set (unitInterval × RootBoundary Q) :=
    {p | rootBoundaryIn Q p.2 ∈ B7Parent.closedImage (C (rootIndex Q k)) (R k)}
  let S (k : RootPort Q) := Homeomorph.prodCongr (Homeomorph.refl unitInterval) (seamToRoot Q k)
  let Iso (k : RootPort Q) :=
    B7Parent.radialIsotopy (C (rootIndex Q k)) (hR k) (hr k) (hp (rootPort Q k)) (hl (rootPort Q k))
  let F (k : RootPort Q) := (S k).symm.trans ((Iso k).trans (S k))
  have hApply (k : RootPort Q) (p : unitInterval × B7Parent.ParentBoundary (rootSeam Q k)) :
      F k (S k p) = S k (Iso k p) := by
    change S k (Iso k ((S k).symm (S k p))) = _
    rw [Homeomorph.symm_apply_apply]
  have hstage (k : RootPort Q) (u : unitInterval) (b : B7Parent.ParentBoundary (rootSeam Q k)) :
      S k (u,b) ∈ K k ↔ b ∈ B7Parent.closedPatch (C (rootIndex Q k)) (R k) := by
    change rootBoundaryIn Q (seamToRoot Q k b) ∈ B7Parent.closedImage (C (rootIndex Q k)) (R k) ↔
      B7Parent.boundaryIn (rootSeam Q k) b ∈ B7Parent.closedImage (C (rootIndex Q k)) (R k)
    rw [seamToRoot_stage]
  have hmark (k : RootPort Q) (u : unitInterval)
      (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
      S k (u,seamAttach (rootSeam Q k) p) =
        (u,positiveIn Q (rootAttach Q k p)) :=
    Prod.ext rfl (seamToRoot_attach Q k p)
  refine ⟨K,F,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro p hi hj
    exact disjoint_left.mp (rad.property.2 hij) hi hj
  · intro k y hy
    obtain ⟨⟨u,b⟩, rfl⟩ := (S k).surjective y
    have h : b ∉ B7Parent.openPatch (C (rootIndex Q k)) (R k) := by
      rintro ⟨p,hn,he⟩
      exact hy ((hstage k u b).2 ⟨p, (show ‖p.2‖ < R k from hn).le, he⟩)
    rw [hApply k]
    exact congrArg (S k) (Prod.ext rfl (B7Parent.radialIsotopy_outside (C (rootIndex Q k)) (hR k) (hr k) (hp (rootPort Q k)) (hl (rootPort Q k)) u b h))
  · intro k p hm
    have hn : p.2.val ∉ negativeFace (RootSign Q) := by
      rintro ⟨a,ha⟩
      have hmark' : rootBoundaryIn Q p.2 ∈ range (rootMark Q 3) :=
        ⟨a,congrArg (rootIn Q) ha⟩
      exact disjoint_left.mp (rad.property.1 k).2.2 hm hmark'
    exact ⟨subset_closure ⟨p.2.property,hn⟩,hn⟩
  · intro k p
    rfl
  · intro k b
    obtain ⟨z,rfl⟩ := (seamToRoot Q k).surjective b
    change F k (S k (0,z)) = S k (0,z)
    rw [hApply]
    exact congrArg (S k) (B7Parent.radialIsotopy_at_zero (C (rootIndex Q k)) (hR k) (hr k)
      (hp (rootPort Q k)) (hl (rootPort Q k)) z)
  · intro u k p
    rw [← hmark k u p]
    exact (hstage k u _).2 (attach_mem_closedPatch (C (rootIndex Q k)) (hR k).le p)
  · intro k p
    rw [← hmark k 1 p, ← hmark k 1 (compressMark (lam (rootPort Q k)) (hp _) (hl _) p), hApply]
    apply congrArg (S k)
    refine Prod.ext rfl (Subtype.ext ?_)
    exact B7Parent.radialIsotopy_mark (C (rootIndex Q k)) (hR k) (hr k) (hp (rootPort Q k)) (hl (rootPort Q k)) p
  · intro u k p hz
    rw [← hmark k u p, hApply]
    exact congrArg (S k) (radial_fixes_attach_zero (C (rootIndex Q k)) (hR k) (hr k) (hp (rootPort Q k)) (hl (rootPort Q k)) p hz u)

end Poincare4D.B7Thinning
