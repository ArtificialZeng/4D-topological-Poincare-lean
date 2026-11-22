import ActualUpperFirstMark

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkParentReplacement (inclusion)
open FiniteKinkCoreGraph (graphSet graphMap AxisInterval intervalQuotientHomeomorph PinchedInterval)
open CassonDesignRealization.ArbitraryTree (nodeBlock block disjoint_regions isClosedEmbedding_nodeBlock)
open GlobalSelfPlumbing (Plane)
open FiniteKinkMarkedAttachment (childInclusion parentInclusion)
open FiniteChildrenCollarAbsorption (outerMap absorption productCollar)

variable (T : LevelTree) (v : Vertex T 6)

abbrev FirstSign := branchSign T v 0
abbrev FirstChildren := FiniteKinkMarkedAttachment.Children (FirstSign T v)
abbrev FirstSpan := Span (outerMap (FirstSign T v)) (firstParentMark T v)

/-- The physical child collars give the actual cylinder coordinates of the first branch successor. -/
def firstSpanHomeomorph : FirstSpan T v ≃ₜ Branch T v 1 :=
  ((SpanParentHomeomorph.homeomorph (outerMap (FirstSign T v))
    (AdjunctionGroupGeneration.parentMap (branchReparamAttach T v 0))
    (branchRootHomeomorph T v).symm).symm.trans
      (FiniteChildrenCylinderComparison.comparison (FirstSign T v) (branchReparamAttach T v 0))).trans
    (branchSuccessorHomeomorph T v 0)

theorem firstSpanHomeomorph_parent (p : FiniteKinkPlumbing.Space (T.sign 6 v)) :
    firstSpanHomeomorph T v (lower (outerMap (FirstSign T v)) (firstParentMark T v) p) =
      branchStep T v 0 (branchRootHomeomorph T v p) := by
  change branchSuccessorHomeomorph T v 0
    (FiniteChildrenCylinderComparison.comparison (FirstSign T v) (branchReparamAttach T v 0)
      (lower (outerMap (FirstSign T v))
        (AdjunctionGroupGeneration.parentMap (branchReparamAttach T v 0)) (branchRootHomeomorph T v p))) = _
  exact congrArg (branchSuccessorHomeomorph T v 0)
    (FiniteChildrenCylinderComparison.comparison_parent (FirstSign T v) (branchReparamAttach T v 0) _) |>.trans
    (branchSuccessorHomeomorph_parent T v 0 _)

theorem firstSpanHomeomorph_cell (b : MappingCylinder (outerMap (FirstSign T v))) :
    firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v) b) =
      branchBlock T v (le_refl 1) (absorption (FirstSign T v) b).1
        (absorption (FirstSign T v) b).2 := by
  change branchSuccessorHomeomorph T v 0
    (FiniteChildrenCylinderComparison.comparison (FirstSign T v) (branchReparamAttach T v 0)
      (cell (outerMap (FirstSign T v))
        (AdjunctionGroupGeneration.parentMap (branchReparamAttach T v 0)) b)) = _
  exact (congrArg (branchSuccessorHomeomorph T v 0)
    (FiniteChildrenCylinderComparison.comparison_children (FirstSign T v) (branchReparamAttach T v 0) b)).trans
    (branchSuccessorHomeomorph_child T v 0 _ _)

/-- The original actual child body, inside its absorbed physical collar. -/
def firstInnerChild (b : FirstChildren T v) : Branch T v 1 :=
  firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
    (mappingCylinderOriginal (outerMap (FirstSign T v)) b))

theorem firstInnerChild_read (b : FirstChildren T v) :
    firstInnerChild T v b =
      branchBlock T v (le_refl 1)
        (absorption (FirstSign T v) (mappingCylinderOriginal (outerMap (FirstSign T v)) b)).1
        (absorption (FirstSign T v) (mappingCylinderOriginal (outerMap (FirstSign T v)) b)).2 :=
  firstSpanHomeomorph_cell T v _

/-- The set of actual points in the original closed inward child collar bands. -/
def firstClosedCollars : Set (Branch T v 1) :=
  range (fun p : FirstTrace T v × I =>
    firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
      (mappingCylinderProduct (outerMap (FirstSign T v)) p)))

theorem firstClosedCollars_read :
    firstClosedCollars T v = range (fun p : FirstTrace T v × I =>
      branchBlock T v (le_refl 1)
        (productCollar (FirstSign T v) (p.1,FiniteChildCollarAbsorption.inwardTime p.2)).1
        (productCollar (FirstSign T v) (p.1,FiniteChildCollarAbsorption.inwardTime p.2)).2) := by
  apply congrArg range
  funext p
  rw [firstSpanHomeomorph_cell, FiniteChildrenCollarAbsorption.absorption_product]

abbrev FirstMovedSpan :=
  Span (outerMap (FirstSign T v)) ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))

/-- Comparison by the full-torus motion, with the original root and child bodies read exactly. -/
def firstMarkEquiv : Branch T v 1 ≃ₕ FirstMovedSpan T v :=
  (firstSpanHomeomorph T v).symm.toHomotopyEquiv.trans
    (HomotopicParentAttachment.spanEquiv (outerMap (FirstSign T v)) (firstParentMotion T v))

/-- The return homotopy in the physical original successor. -/
def firstMarkReturn :
    ((firstMarkEquiv T v).invFun.comp (firstMarkEquiv T v).toFun).Homotopy
      (ContinuousMap.id (Branch T v 1)) := by
  let e := firstSpanHomeomorph T v
  let ec : C(FirstSpan T v,Branch T v 1) := e
  let es : C(Branch T v 1,FirstSpan T v) := e.symm
  let H := (HomotopicParentAttachment.returnHomotopy (outerMap (FirstSign T v))
    (firstParentMotion T v)).toHomotopy
  exact ((ContinuousMap.Homotopy.refl ec).comp (H.compContinuousMap es)).cast rfl
    (ContinuousMap.ext fun x => e.apply_symm_apply x)

theorem firstMarkReturn_parent (t : I) (p : FiniteKinkPlumbing.Space (T.sign 6 v)) :
    firstMarkReturn T v (t,branchStep T v 0 (branchRootHomeomorph T v p)) =
      branchStep T v 0 (branchRootHomeomorph T v p) := by
  let e := firstSpanHomeomorph T v
  let z := lower (outerMap (FirstSign T v)) (firstParentMark T v) p
  rw [← firstSpanHomeomorph_parent T v p]
  change e (HomotopicParentAttachment.returnMap (outerMap (FirstSign T v))
    (firstParentMotion T v) (t,e.symm (e z))) = e z
  rw [e.symm_apply_apply]
  rfl

theorem firstMarkReturn_innerChild (t : I) (b : FirstChildren T v) :
    firstMarkReturn T v (t,firstInnerChild T v b) = firstInnerChild T v b := by
  let e := firstSpanHomeomorph T v
  let z := cell (outerMap (FirstSign T v)) (firstParentMark T v)
    (mappingCylinderOriginal (outerMap (FirstSign T v)) b)
  change e (HomotopicParentAttachment.returnMap (outerMap (FirstSign T v))
    (firstParentMotion T v) (t,e.symm (e z))) = e z
  rw [e.symm_apply_apply]
  rfl

theorem firstMarkReturn_fixed_off_collars (t : I) (x : Branch T v 1)
    (hx : x ∉ firstClosedCollars T v) : firstMarkReturn T v (t,x) = x := by
  let e := firstSpanHomeomorph T v
  rw [← e.apply_symm_apply x] at hx ⊢
  generalize hz : e.symm x = z at hx ⊢
  induction z using Quot.ind with
  | mk z =>
    rcases z with b | p
    · induction b using Quot.ind with
      | mk b =>
        rcases b with a | b
        · exact False.elim (hx ⟨a,rfl⟩)
        · exact firstMarkReturn_innerChild T v t b
    · change firstMarkReturn T v (t,firstSpanHomeomorph T v
        (lower (outerMap (FirstSign T v)) (firstParentMark T v) p)) =
          firstSpanHomeomorph T v (lower (outerMap (FirstSign T v)) (firstParentMark T v) p)
      rw [firstSpanHomeomorph_parent T v p]
      exact firstMarkReturn_parent T v t p

/-- The positive real endpoint of the child's original axis, on the complete marked torus. -/
def axisMark (n : ℕ) : FiniteKinkPorts.OuterTorus n :=
  (⟨(FiniteKinkPorts.outerRadius n : ℂ), by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg]
    exact (FiniteKinkPorts.outerRadius_pos n).le⟩, GlobalPlumbingCore.normalZero)

def axisGraphEndpoint {n : ℕ} (sign : Fin n → Bool) : PinchedInterval n :=
  let p : AxisInterval n := ⟨FiniteKinkPorts.outerRadius n,
    ⟨neg_le_self (FiniteKinkPorts.outerRadius_pos n).le, le_rfl⟩⟩
  (intervalQuotientHomeomorph sign).symm ⟨graphMap sign p,mem_range_self p⟩

theorem axisGraphEndpoint_read {n : ℕ} (sign : Fin n → Bool) :
    inclusion sign (axisGraphEndpoint sign) = FiniteKinkPlumbing.outerMark sign (axisMark n) := by
  let p : AxisInterval n := ⟨FiniteKinkPorts.outerRadius n,
    ⟨neg_le_self (FiniteKinkPorts.outerRadius_pos n).le, le_rfl⟩⟩
  change ((intervalQuotientHomeomorph sign) ((intervalQuotientHomeomorph sign).symm
    ⟨graphMap sign p,mem_range_self p⟩)).val.val = _
  rw [Homeomorph.apply_symm_apply]
  exact FiniteKinkCore.core_outerCircle sign (axisMark n).1

/-- One actual closed arc per child, from the absorbed child axis to the original seam. -/
def firstCollarArc (w : BranchVertex T v 1) : C(I,Branch T v 1) :=
  ⟨fun t => firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
      (mappingCylinderProduct (outerMap (FirstSign T v)) (⟨w,axisMark (FirstCount T v w)⟩,t))),
    (firstSpanHomeomorph T v).continuous.comp
      ((cell (outerMap (FirstSign T v)) (firstParentMark T v)).continuous.comp
        ((mappingCylinderProduct (outerMap (FirstSign T v))).continuous.comp
          (continuous_const.prodMk continuous_id)))⟩

theorem firstCollarArc_zero (w : BranchVertex T v 1) :
    firstCollarArc T v w 0 = firstInnerChild T v
      ⟨w, inclusion (FirstSign T v w) (axisGraphEndpoint (FirstSign T v w))⟩ := by
  change firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
    (mappingCylinderProduct (outerMap (FirstSign T v)) (⟨w,axisMark (FirstCount T v w)⟩,0))) = _
  rw [mappingCylinder_seam, axisGraphEndpoint_read]
  rfl

theorem firstCollarArc_one (w : BranchVertex T v 1) :
    firstCollarArc T v w 1 = branchStep T v 0
      (branchRootHomeomorph T v (firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩)) := by
  change firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
    (freeEnd (outerMap (FirstSign T v)) ⟨w,axisMark (FirstCount T v w)⟩)) = _
  rw [seam]
  exact firstSpanHomeomorph_parent T v _

def firstCollarArcFamily : C((BranchVertex T v 1 × I),Branch T v 1) :=
  ⟨fun p => firstCollarArc T v p.1 p.2, by
    rw [continuous_prod_of_discrete_left]
    exact fun w => (firstCollarArc T v w).continuous⟩

private theorem firstBlocks_injective :
    Function.Injective (fun b : FirstChildren T v => branchBlock T v (le_refl 1) b.1 b.2) := by
  rintro ⟨w,p⟩ ⟨u,q⟩ he
  have hc : nodeBlock T 7 w.val p = nodeBlock T 7 u.val q :=
    congrArg (fun x : Branch T v 1 => x.val.val) he
  have hw : w = u := by
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (disjoint_regions T 7 hne) ⟨block _ p,rfl⟩ ⟨block _ q,hc.symm⟩
  subst u
  exact congrArg (Sigma.mk w) ((isClosedEmbedding_nodeBlock T 7 w.val).injective hc)

theorem firstInnerChild_injective : Function.Injective (firstInnerChild T v) := by
  intro b c he
  rw [firstInnerChild_read, firstInnerChild_read] at he
  exact (isEmbedding_mappingCylinderOriginal (outerMap (FirstSign T v))).injective
    ((absorption (FirstSign T v)).injective (firstBlocks_injective T v he))

theorem isClosedEmbedding_firstCollarArcFamily :
    IsClosedEmbedding (firstCollarArcFamily T v) := by
  classical
  apply (firstCollarArcFamily T v).continuous.isClosedEmbedding
  rintro ⟨w,t⟩ ⟨u,r⟩ he
  let p := FiniteChildOuterCollar.collar (FirstSign T v w)
    (axisMark (FirstCount T v w),FiniteChildCollarAbsorption.inwardTime t)
  let q := FiniteChildOuterCollar.collar (FirstSign T v u)
    (axisMark (FirstCount T v u),FiniteChildCollarAbsorption.inwardTime r)
  have hb : branchBlock T v (le_refl 1) w p = branchBlock T v (le_refl 1) u q := by
    change firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
        (mappingCylinderProduct (outerMap (FirstSign T v)) (⟨w,axisMark (FirstCount T v w)⟩,t))) =
      firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
        (mappingCylinderProduct (outerMap (FirstSign T v)) (⟨u,axisMark (FirstCount T v u)⟩,r))) at he
    rw [firstSpanHomeomorph_cell, firstSpanHomeomorph_cell,
      FiniteChildrenCollarAbsorption.absorption_product, FiniteChildrenCollarAbsorption.absorption_product] at he
    exact he
  have hc : (⟨w,p⟩ : FirstChildren T v) = ⟨u,q⟩ := firstBlocks_injective T v hb
  have hw : w = u := congrArg Sigma.fst hc
  subst u
  have hn := (FiniteChildOuterCollar.isClosedEmbedding_collar (FirstSign T v w)).injective
    (eq_of_heq (Sigma.mk.inj hc).2)
  have ht := congrArg (fun z : FiniteKinkPorts.OuterTorus (FirstCount T v w) × I => (z.2 : ℝ)) hn
  have heq : t = r := by
    apply Subtype.ext
    change (1/4 : ℝ) * (1 - (t : ℝ)) = (1/4 : ℝ) * (1 - (r : ℝ)) at ht
    linarith
  exact congrArg (Prod.mk w) heq

theorem firstCollarArc_eq_innerChild_iff (w : BranchVertex T v 1) (t : I) (b : FirstChildren T v) :
    firstCollarArc T v w t = firstInnerChild T v b ↔
      t = 0 ∧ b = ⟨w, inclusion (FirstSign T v w) (axisGraphEndpoint (FirstSign T v w))⟩ := by
  constructor
  · intro h
    let a : FirstTrace T v := ⟨w,axisMark (FirstCount T v w)⟩
    have hb : mappingCylinderProduct (outerMap (FirstSign T v)) (a,t) =
        mappingCylinderOriginal (outerMap (FirstSign T v)) b := by
      apply (absorption (FirstSign T v)).injective
      apply firstBlocks_injective T v
      change firstSpanHomeomorph T v
        (cell (outerMap (FirstSign T v)) (firstParentMark T v)
          (mappingCylinderProduct (outerMap (FirstSign T v)) (a,t))) =
        firstSpanHomeomorph T v (cell (outerMap (FirstSign T v)) (firstParentMark T v)
          (mappingCylinderOriginal (outerMap (FirstSign T v)) b)) at h
      rw [firstSpanHomeomorph_cell, firstSpanHomeomorph_cell] at h
      exact h
    obtain ⟨ht,he⟩ := (mappingCylinder_product_eq_original_iff _ _ _).mp hb
    refine ⟨ht,he.symm.trans ?_⟩
    exact congrArg (Sigma.mk w) (axisGraphEndpoint_read (FirstSign T v w)).symm
  · rintro ⟨rfl,rfl⟩
    exact firstCollarArc_zero T v w

def firstInnerGraphs : C((Σ w : BranchVertex T v 1,PinchedInterval (FirstCount T v w)),Branch T v 1) :=
  ⟨fun p => firstInnerChild T v ⟨p.1,inclusion (FirstSign T v p.1) p.2⟩, by
    apply continuous_sigma
    intro w
    exact (firstSpanHomeomorph T v).continuous.comp
      ((cell (outerMap (FirstSign T v)) (firstParentMark T v)).continuous.comp
        ((mappingCylinderOriginal (outerMap (FirstSign T v))).continuous.comp
          (continuous_sigmaMk.comp (inclusion (FirstSign T v w)).continuous)))⟩

theorem isClosedEmbedding_firstInnerGraphs : IsClosedEmbedding (firstInnerGraphs T v) := by
  classical
  apply (firstInnerGraphs T v).continuous.isClosedEmbedding
  rintro ⟨w,p⟩ ⟨u,q⟩ h
  have he : (⟨w,inclusion (FirstSign T v w) p⟩ : FirstChildren T v) =
      ⟨u,inclusion (FirstSign T v u) q⟩ := firstInnerChild_injective T v h
  have hw : w = u := congrArg Sigma.fst he
  subst u
  exact congrArg (Sigma.mk w) ((isClosedEmbedding_nativeBlockGraph (FirstSign T v w)).injective
    (eq_of_heq (Sigma.mk.inj he).2))


end Poincare4D.ActualMitosis
