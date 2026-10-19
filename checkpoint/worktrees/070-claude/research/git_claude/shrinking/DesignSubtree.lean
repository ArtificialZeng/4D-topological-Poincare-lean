import DesignDefining

/-!
# CL-003-DESIGNSUBTREE — the descendant subtree of a design tree

For a design tree `D`, a depth `k` and a torus `a : D.N k`:

* `D.anc k i b : D.N k`: the ancestor at depth `k` of a vertex `b : D.N (k + i)`, through the parent map;
* `D.sub k a : DesignTree`: the descendants of `a`. Its index sets are `N i = {b : D.N (k + i) // D.anc k i b = a}`,
  the original finite index sets as subtypes. Ramification, signs and parent data are inherited, the root is
  `⟨a, rfl⟩`, and injectivity of the parent map comes from `D.parent_inj`. There is no positivity or surviving-branch
  premise; descendant sets may be empty;
* `sub_χ_apply`: chart compatibility from the recursive definitions,
  `D.χ k a ((D.sub k a).χ i b p) = D.χ (k + i) b.1 p` for every point `p`;
* `sub_torus`: `(D.sub k a).torus ((D.χ k a).trans e) i b = D.torus e (k + i) b.1`;
* **`sub_stage`**: `(D.sub k a).stage ((D.χ k a).trans e) i = D.stage e (k + i) ∩ D.torus e k a`, a whole-set
  identity from the nesting of tori along `anc` and the disjointness of the depth-`k` tori;
* `sub_root_source`, `shrinksInside_rel_sub`: the root chart of the subtree satisfies the source condition, so Lemma
  8.1 of `DesignTree.lean` applies to the subtree, stated in the original stages;
* cases: `sub_stage_zero` (depth zero of the subtree is the torus `a`), `sub_stage_root` (`k = 0` gives the whole
  design), `sub_stage_empty` (`D.r k a = 0` gives an empty first stage).
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function

namespace DesignTree

variable (D : DesignTree)

/-- The ancestor at depth `k` of a vertex of depth `k + i`. -/
def anc (k : ℕ) : ∀ i, D.N (k + i) → D.N k
  | 0, b => b
  | i + 1, b => anc k i (D.parent (k + i) b).1.1

theorem anc_zero (k : ℕ) (b : D.N k) : D.anc k 0 b = b := rfl

theorem anc_succ (k i : ℕ) (b : D.N (k + i + 1)) : D.anc k (i + 1) b = D.anc k i (D.parent (k + i) b).1.1 := rfl

/-- **The descendant subtree** of the torus `a` of depth `k`. -/
def sub (k : ℕ) (a : D.N k) : DesignTree where
  N i := {b : D.N (k + i) // D.anc k i b = a}
  fin i := by
    classical
    exact Subtype.fintype _
  uniq := { default := ⟨a, rfl⟩, uniq := fun b => Subtype.ext b.2 }
  r i b := D.r (k + i) b.1
  sgn i b := D.sgn (k + i) b.1
  parent i b := (⟨⟨(D.parent (k + i) b.1).1.1, b.2⟩, (D.parent (k + i) b.1).1.2⟩, (D.parent (k + i) b.1).2)
  parent_inj i b b' h := by
    have h' := congrArg (fun q => ((⟨q.1.1.1, q.1.2⟩ : Σ c : D.N (k + i), Fin (D.r (k + i) c)), q.2)) h
    exact Subtype.ext (D.parent_inj (k + i) h')

theorem sub_N (k : ℕ) (a : D.N k) (i : ℕ) : (D.sub k a).N i = {b : D.N (k + i) // D.anc k i b = a} := rfl

/-- **Chart compatibility**, from the recursive definitions of the charts. -/
theorem sub_χ_apply (k : ℕ) (a : D.N k) : ∀ (i : ℕ) (b : (D.sub k a).N i) (p : Ambient),
    D.χ k a ((D.sub k a).χ i b p) = D.χ (k + i) b.1 p
  | 0, ⟨b, hb⟩, p => by
      change b = a at hb
      subst hb
      rfl
  | i + 1, b, p => by
      rw [DesignTree.χ_succ_apply (D.sub k a) i b p, sub_χ_apply k a i]
      rfl

variable {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source)

/-- The tori of the subtree, in its root chart, are the original tori. -/
theorem sub_torus (k : ℕ) (a : D.N k) (i : ℕ) (b : (D.sub k a).N i) :
    (D.sub k a).torus ((D.χ k a).trans e) i b = D.torus e (k + i) b.1 := by
  have hfun : (((D.sub k a).χ i b).trans ((D.χ k a).trans e) : Ambient → X) =
      ((D.χ (k + i) b.1).trans e : Ambient → X) := by
    funext p
    show e (D.χ k a ((D.sub k a).χ i b p)) = e (D.χ (k + i) b.1 p)
    rw [D.sub_χ_apply k a i b p]
  show (((D.sub k a).χ i b).trans ((D.χ k a).trans e) : Ambient → X) '' solidTorus 2 =
    ((D.χ (k + i) b.1).trans e : Ambient → X) '' solidTorus 2
  rw [hfun]

/-- A torus lies in the torus of its ancestor. -/
theorem torus_subset_anc (k : ℕ) : ∀ (i : ℕ) (b : D.N (k + i)), D.torus e (k + i) b ⊆ D.torus e k (D.anc k i b)
  | 0, _ => subset_rfl
  | i + 1, b => (D.torus_succ_subset e (k + i) b).trans (torus_subset_anc k i _)

include he in
/-- **CL-003-DESIGNSUBTREE.** The stages of the descendant subtree, in its root chart, are exactly the parts of the
original stages inside the torus `a`. -/
theorem sub_stage (k : ℕ) (a : D.N k) (i : ℕ) :
    (D.sub k a).stage ((D.χ k a).trans e) i = D.stage e (k + i) ∩ D.torus e k a := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    rw [D.sub_torus e k a i b] at hb
    refine ⟨mem_iUnion.2 ⟨b.1, hb⟩, ?_⟩
    have h := D.torus_subset_anc e k i b.1 hb
    rwa [b.2] at h
  · rintro ⟨hx, hxa⟩
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    have hanc : D.anc k i b = a := by
      by_contra hne
      exact Set.disjoint_left.1 (D.torus_disjoint e he k hne) (D.torus_subset_anc e k i b hb) hxa
    refine mem_iUnion.2 ⟨⟨b, hanc⟩, ?_⟩
    rw [D.sub_torus e k a i ⟨b, hanc⟩]
    exact hb

include he in
/-- The root chart of the subtree satisfies the source condition. -/
theorem sub_root_source (k : ℕ) (a : D.N k) : solidTorus 2 ⊆ ((D.χ k a).trans e).source :=
  D.χe_source e he k a

include he in
/-- **Lemma 8.1 for the subtree, in the original stages**: the parts of the stages inside the torus `a` shrink inside
each other, by homeomorphisms of `X` fixing the plane disk of `a`. -/
theorem shrinksInside_rel_sub (k : ℕ) (a : D.N k) :
    ShrinksInside (fun i => D.stage e (k + i) ∩ D.torus e k a)
      (((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2)) := by
  have h := (D.sub k a).shrinksInside_rel_stage ((D.χ k a).trans e) (D.sub_root_source e he k a)
  have hfun : (D.sub k a).stage ((D.χ k a).trans e) = fun i => D.stage e (k + i) ∩ D.torus e k a :=
    funext fun i => D.sub_stage e he k a i
  rwa [hfun] at h

/-! ### Root and empty-branch cases -/

include he in
/-- Depth zero of the subtree is the torus `a` itself. -/
theorem sub_stage_zero (k : ℕ) (a : D.N k) : (D.sub k a).stage ((D.χ k a).trans e) 0 = D.torus e k a := by
  rw [D.sub_stage e he k a 0]
  exact inter_eq_right.2 (subset_iUnion (D.torus e k) a)

/-- The depth-zero stage is the torus of the unique root. -/
theorem stage_zero_eq_torus (a : D.N 0) : D.stage e 0 = D.torus e 0 a := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    rwa [show b = a from (D.uniq.uniq b).trans (D.uniq.uniq a).symm] at hb
  · intro hx
    exact mem_iUnion.2 ⟨a, hx⟩

theorem stage_subset_stage_zero' (i : ℕ) : D.stage e i ⊆ D.stage e 0 := by
  induction i with
  | zero => exact subset_rfl
  | succ i ih => exact (D.stage_succ_subset e i).trans ih

include he in
/-- The root case: the subtree of the root is the whole design. -/
theorem sub_stage_root (a : D.N 0) (i : ℕ) : (D.sub 0 a).stage ((D.χ 0 a).trans e) i = D.stage e i := by
  rw [D.sub_stage e he 0 a i, Nat.zero_add, ← D.stage_zero_eq_torus e a]
  exact inter_eq_left.2 (D.stage_subset_stage_zero' e i)

/-- The empty-branch case: a torus without sub-tori has an empty first subtree stage. -/
theorem sub_stage_empty (k : ℕ) (a : D.N k) (h : D.r k a = 0) :
    (D.sub k a).stage ((D.χ k a).trans e) 1 = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨b, -⟩ := mem_iUnion.1 hx
  have hb : (D.parent k b.1).1.1 = a := b.2
  have hj := (D.parent k b.1).1.2
  rw [hb, h] at hj
  exact hj.elim0

end DesignTree

#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_χ_apply
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_torus
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_stage
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_root_source
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.shrinksInside_rel_sub
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_stage_zero
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_stage_root
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.sub_stage_empty

end Poincare4D.BingShrinking.Whitehead
