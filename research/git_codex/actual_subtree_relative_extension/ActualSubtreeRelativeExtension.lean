import ActualCapRelativeExtension
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions

/-! A relative homeomorphism of one actual finite-address node handle is
extended to the actual original root handle, along its original cap chain. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualSubtreeRelativeExtension
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree
open ActualMultiChildFramed (parentOuterN)
open ActualCapRelativeExtension (FixesOuter fixesOuter_symm extendCap extendCap_cap
  extendCap_outer extendCap_outside)

/-- The one actual parent-step lift, with no change of the original cap. -/
def liftParent (T : LevelTree) (d : ℕ) (v : Vertex T (d+1))
    (h : NodeHandle T (d+1) v ≃ₜ NodeHandle T (d+1) v) (hh : FixesOuter h) :
    NodeHandle T d (T.children d v).1 ≃ₜ NodeHandle T d (T.children d v).1 :=
  extendCap (T.sign d (T.children d v).1) (T.children d v).2
    (T.kinkCount (d+1) v) h hh

theorem liftParent_outer (T : LevelTree) (d : ℕ) (v : Vertex T (d+1))
    (h : NodeHandle T (d+1) v ≃ₜ NodeHandle T (d+1) v) (hh : FixesOuter h) :
    FixesOuter (liftParent T d v h hh) :=
  fun a => extendCap_outer _ _ _ h hh a

theorem liftParent_cap (T : LevelTree) (d : ℕ) (v : Vertex T (d+1))
    (h : NodeHandle T (d+1) v ≃ₜ NodeHandle T (d+1) v) (hh : FixesOuter h)
    (x : NodeHandle T (d+1) v) :
    liftParent T d v h hh
      (cap (T.sign d (T.children d v).1) (T.children d v).2 (T.kinkCount (d+1) v) x) =
    cap (T.sign d (T.children d v).1) (T.children d v).2 (T.kinkCount (d+1) v) (h x) :=
  extendCap_cap _ _ _ h hh x

/-- Follow exactly the original parent chain; at the root use h itself. -/
noncomputable def extendSubtree (T : LevelTree) (d : ℕ) : (v : Vertex T d) →
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) → FixesOuter h →
      (RootHandle T ≃ₜ RootHandle T) :=
  Nat.rec (motive := fun d => (v : Vertex T d) →
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) → FixesOuter h →
      (RootHandle T ≃ₜ RootHandle T))
    (fun v h _ => by
      have hv := rootVertex_unique T v
      subst v
      exact h)
    (fun d ih v h hh => ih (T.children d v).1
      (liftParent T d v h hh) (liftParent_outer T d v h hh)) d

theorem extendSubtree_root (T : LevelTree)
    (h : NodeHandle T 0 (rootVertex T) ≃ₜ NodeHandle T 0 (rootVertex T))
    (hh : FixesOuter h) : extendSubtree T 0 (rootVertex T) h hh = h := rfl

theorem extendSubtree_node (T : LevelTree) : ∀ (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (x : NodeHandle T d v),
    extendSubtree T d v h hh (nodeEmbedding T d v x) = nodeEmbedding T d v (h x)
  | 0, v, h, hh, x => by
    have hv := rootVertex_unique T v
    subst v
    rfl
  | d+1, v, h, hh, x => by
    change extendSubtree T d (T.children d v).1
      (liftParent T d v h hh) (liftParent_outer T d v h hh)
      (nodeEmbedding T d (T.children d v).1
        (cap (T.sign d (T.children d v).1) (T.children d v).2
          (T.kinkCount (d+1) v) x)) = _
    rw [extendSubtree_node T d, liftParent_cap]
    rfl

theorem extendSubtree_outer (T : LevelTree) : ∀ (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h),
    FixesOuter (extendSubtree T d v h hh)
  | 0, v, h, hh => by
    have hv := rootVertex_unique T v
    subst v
    exact hh
  | d+1, v, h, hh =>
    extendSubtree_outer T d (T.children d v).1
      (liftParent T d v h hh) (liftParent_outer T d v h hh)

theorem extendSubtree_rootOuter (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    extendSubtree T d v h hh (rootOuter T a) = rootOuter T a :=
  extendSubtree_outer T d v h hh a

/-- Support is inside the whole original subtree region, in actual root coordinates. -/
theorem extendSubtree_outside (T : LevelTree) : ∀ (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (x : RootHandle T), x ∉ region T d v → extendSubtree T d v h hh x = x
  | 0, v, h, hh, x, hx => by
    have hv := rootVertex_unique T v
    subst v
    exact (hx ⟨x, rfl⟩).elim
  | d+1, v, h, hh, x, hx => by
    by_cases hp : x ∈ region T d (T.children d v).1
    · obtain ⟨y, rfl⟩ := hp
      change extendSubtree T d (T.children d v).1
        (liftParent T d v h hh) (liftParent_outer T d v h hh)
        (nodeEmbedding T d (T.children d v).1 y) = _
      rw [extendSubtree_node]
      apply congrArg (nodeEmbedding T d (T.children d v).1)
      apply extendCap_outside
      rintro ⟨z, hz⟩
      exact hx ⟨z, congrArg (nodeEmbedding T d (T.children d v).1) hz⟩
    · exact extendSubtree_outside T d (T.children d v).1
        (liftParent T d v h hh) (liftParent_outer T d v h hh) x hp

theorem extendSubtree_symm_node (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (x : NodeHandle T d v) :
    (extendSubtree T d v h hh).symm (nodeEmbedding T d v x) =
      nodeEmbedding T d v (h.symm x) := by
  apply (extendSubtree T d v h hh).injective
  rw [Homeomorph.apply_symm_apply, extendSubtree_node, Homeomorph.apply_symm_apply]

theorem extendSubtree_symm_outside (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (x : RootHandle T) (hx : x ∉ region T d v) :
    (extendSubtree T d v h hh).symm x = x := by
  apply (extendSubtree T d v h hh).injective
  rw [Homeomorph.apply_symm_apply, extendSubtree_outside T d v h hh x hx]

/-- The actual embedded region plus its complement determine the producer. -/
theorem root_homeomorph_ext (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (E F : RootHandle T ≃ₜ RootHandle T)
    (hin : ∀ x, E (nodeEmbedding T d v x) = F (nodeEmbedding T d v x))
    (hout : ∀ x, x ∉ region T d v → E x = F x) : E = F := by
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ region T d v
  · obtain ⟨y, rfl⟩ := hx
    exact hin y
  · exact hout x hx

theorem extendSubtree_symm (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h) :
    (extendSubtree T d v h hh).symm =
      extendSubtree T d v h.symm (fixesOuter_symm h hh) := by
  apply root_homeomorph_ext T d v
  · intro x
    rw [extendSubtree_symm_node, extendSubtree_node]
  · intro x hx
    rw [extendSubtree_symm_outside T d v h hh x hx,
      extendSubtree_outside T d v h.symm (fixesOuter_symm h hh) x hx]

theorem extendSubtree_range (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h) :
    extendSubtree T d v h hh '' region T d v = region T d v := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨h y, (extendSubtree_node T d v h hh y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨nodeEmbedding T d v (h.symm y), ⟨h.symm y, rfl⟩, ?_⟩
    rw [extendSubtree_node, Homeomorph.apply_symm_apply]

/-- Lifting at one original address respects actual node-homeomorphism composition. -/
theorem extendSubtree_trans (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h g : NodeHandle T d v ≃ₜ NodeHandle T d v)
    (hh : FixesOuter h) (hg : FixesOuter g) :
    (extendSubtree T d v h hh).trans (extendSubtree T d v g hg) =
      extendSubtree T d v (h.trans g) (fun a => (congrArg g (hh a)).trans (hg a)) := by
  apply root_homeomorph_ext T d v
  · intro x
    change extendSubtree T d v g hg (extendSubtree T d v h hh
      (nodeEmbedding T d v x)) = _
    rw [extendSubtree_node, extendSubtree_node, extendSubtree_node]
    rfl
  · intro x hx
    change extendSubtree T d v g hg (extendSubtree T d v h hh x) = _
    rw [extendSubtree_outside T d v h hh x hx,
      extendSubtree_outside T d v g hg x hx,
      extendSubtree_outside T d v (h.trans g)
        (fun a => (congrArg g (hh a)).trans (hg a)) x hx]

theorem extendSubtree_refl (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    extendSubtree T d v (Homeomorph.refl _) (fun _ => rfl) = Homeomorph.refl _ := by
  apply root_homeomorph_ext T d v
  · intro x
    exact extendSubtree_node T d v _ _ x
  · intro x hx
    exact extendSubtree_outside T d v _ _ x hx

/-- Every geometrically disjoint original whole subtree is fixed pointwise. -/
theorem extendSubtree_disjoint (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (e : ℕ) (w : Vertex T e) (hd : Disjoint (region T d v) (region T e w))
    (x : NodeHandle T e w) :
    extendSubtree T d v h hh (nodeEmbedding T e w x) = nodeEmbedding T e w x := by
  apply extendSubtree_outside
  intro hx
  exact disjoint_left.mp hd hx ⟨x, rfl⟩

theorem extendSubtree_same_level (T : LevelTree) (d : ℕ) (v w : Vertex T d)
    (hvw : v ≠ w) (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (x : NodeHandle T d w) :
    extendSubtree T d v h hh (nodeEmbedding T d w x) = nodeEmbedding T d w x :=
  extendSubtree_disjoint T d v h hh d w (disjoint_regions T d hvw) x

/-- Iteration of the ORIGINAL parent relation on ORIGINAL vertices only. -/
noncomputable def ancestorAt (T : LevelTree) (d r : ℕ) : Vertex T (d+r) → Vertex T d :=
  Nat.rec (motive := fun r => Vertex T (d+r) → Vertex T d) (fun v => v)
    (fun r ih v => ih (CassonGeometricControl.parent T (d+r) v)) r

theorem region_subset_ancestorAt (T : LevelTree) (d : ℕ) :
    ∀ (r : ℕ) (v : Vertex T (d+r)),
      region T (d+r) v ⊆ region T d (ancestorAt T d r v)
  | 0, _ => Subset.rfl
  | r+1, v => (region_nested T (d+r) v).trans
      (region_subset_ancestorAt T d r (CassonGeometricControl.parent T (d+r) v))

/-- Incomparable original addresses with the moved node at the shallower depth. -/
theorem extendSubtree_deeper_incomparable (T : LevelTree) (d r : ℕ)
    (v : Vertex T d) (w : Vertex T (d+r)) (hvw : v ≠ ancestorAt T d r w)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (x : NodeHandle T (d+r) w) :
    extendSubtree T d v h hh (nodeEmbedding T (d+r) w x) =
      nodeEmbedding T (d+r) w x :=
  extendSubtree_disjoint T d v h hh (d+r) w
    ((disjoint_regions T d hvw).mono Subset.rfl (region_subset_ancestorAt T d r w)) x

/-- Incomparable original addresses with the moved node at the deeper depth. -/
theorem extendSubtree_shallower_incomparable (T : LevelTree) (d r : ℕ)
    (v : Vertex T (d+r)) (w : Vertex T d) (hvw : ancestorAt T d r v ≠ w)
    (h : NodeHandle T (d+r) v ≃ₜ NodeHandle T (d+r) v) (hh : FixesOuter h)
    (x : NodeHandle T d w) :
    extendSubtree T (d+r) v h hh (nodeEmbedding T d w x) = nodeEmbedding T d w x :=
  extendSubtree_disjoint T (d+r) v h hh d w
    ((disjoint_regions T d hvw).mono (region_subset_ancestorAt T d r v) Subset.rfl) x

end Poincare4D.ActualSubtreeRelativeExtension
