import Poincare4D.SignedPolarCoordinates

/-! Exact lifting of both actual attaching traces into the short polar
coordinate family. These are geometric identities of the actual maps. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentEdge

open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner
open LocalPlumbingInwardCollar (Time zeroTime)

def parentRaw (negative : Bool) (c d : ℝ) (q : PolarParentSource negative c d) : RawPolarSource :=
  q.1.1.1

def parentDeficit (negative : Bool) (c d : ℝ) (q : PolarParentSource negative c d) : ℝ :=
  ((parentRaw negative c d q).2.1:ℝ)

def smallParentSet (negative : Bool) (c d : ℝ) : Set (PolarParentSource negative c d) :=
  {q | parentDeficit negative c d q < normalRadius/2}

theorem isOpen_smallParentSet (negative : Bool) (c d : ℝ) : IsOpen (smallParentSet negative c d) :=
  isOpen_lt (by unfold parentDeficit parentRaw; fun_prop) continuous_const

abbrev SmallParentSource (negative : Bool) (c d : ℝ) := smallParentSet negative c d

def smallParentCoordinates (negative : Bool) (c d : ℝ) : SmallParentSource negative c d → Space negative :=
  parentPolarCoordinates negative c d ∘ Subtype.val

theorem isOpenEmbedding_smallParentCoordinates (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (smallParentCoordinates negative c d) :=
  (isOpenEmbedding_parentPolarCoordinates negative c d).comp
    (isOpen_smallParentSet negative c d).isOpenEmbedding_subtypeVal

def smallParentTrace (negative : Bool) (c d : ℝ) (a : PolarTrace) : SmallParentSource negative c d :=
  ⟨(polarTubeTrace negative c d a,zeroTime),a.2.1.2.2⟩

theorem smallParentCoordinates_trace (negative : Bool) (c d : ℝ) (a : PolarTrace) :
    smallParentCoordinates negative c d (smallParentTrace negative c d a) =
      BoundaryTubeMarking.attachMap negative (polarMark c d a) :=
  parentPolarCoordinates_trace negative c d a

theorem lift_child_trace (negative : Bool) (c d : ℝ) (a : OuterTorus) (q : OuterCornerSource)
    (h : outerMark negative a = outerCornerMap negative c d q) :
    ∃ a₀ : PolarTrace, cornerTrace a₀ = q ∧ polarMark c d a₀ = a := by
  have he : outerMarkOutside a = outerCornerOutside c d q :=
    (isClosedEmbedding_outsideInclusion negative).injective h
  have hn := congrArg (fun x : Outside => ‖(x.1:Plane)‖) he
  change ‖(a.1:Plane)‖ = ‖((outerCornerOutside c d q).1:Plane)‖ at hn
  rw [mem_sphere_zero_iff_norm.mp a.1.2,outerCornerOutside_norm_base] at hn
  have hy : (q.1.1:ℝ) = 0 := by linarith
  let a₀ : PolarTrace := (q.1.2,q.2)
  have hq : cornerTrace a₀ = q := by
    apply Prod.ext
    · apply Prod.ext
      · exact Subtype.ext hy.symm
      · rfl
    · rfl
  refine ⟨a₀,hq,(isClosedEmbedding_outerMark negative).injective ?_⟩
  exact (outerCorner_trace negative c d a₀).symm.trans
    ((congrArg (outerCornerMap negative c d) hq).trans h.symm)

theorem lift_parent_trace (negative : Bool) (c d : ℝ) (a : OuterTorus)
    (q : SmallParentSource negative c d)
    (h : BoundaryTubeMarking.attachMap negative a = smallParentCoordinates negative c d q) :
    ∃ a₀ : PolarTrace, smallParentTrace negative c d a₀ = q ∧ polarMark c d a₀ = a := by
  have he : parentMark negative a =
      (polarTubeCoordinates negative c d q.1.1,q.1.2) :=
    (isOpenEmbedding_parentCoordinates negative).injective
      ((parentCoordinates_mark negative a).trans h)
  have ht : zeroTime = q.1.2 := congrArg Prod.snd he
  have hw := congrArg (fun x : ParentSource negative => (x.1.1.2:Plane)) he
  have hk : 0 < BoundaryProtectedTube.radius negative/normalRadius :=
    div_pos (BoundaryProtectedTube.radius_pos negative) (by norm_num)
  have hb : ‖(scaledNormal negative a:Plane)‖ ≤ BoundaryProtectedTube.radius negative :=
    mem_closedBall_zero_iff.mp
      (BoundaryTubeMarking.diskScale normalRadius (BoundaryProtectedTube.radius negative)
        (by norm_num) (BoundaryProtectedTube.radius_pos negative) a.2).2
  change (scaledNormal negative a:Plane) =
    (BoundaryProtectedTube.radius negative/normalRadius) •
      signedRadialWindow normalRadius d (parentRaw negative c d q.1).2 at hw
  rw [hw,norm_smul,Real.norm_eq_abs,abs_of_pos hk,norm_signedRadialWindow] at hb
  have hm : (BoundaryProtectedTube.radius negative/normalRadius)*normalRadius =
      BoundaryProtectedTube.radius negative := div_mul_cancel₀ _ (by norm_num)
  have hx : 0 ≤ parentDeficit negative c d q.1 := by
    change 0 ≤ ((parentRaw negative c d q.1).2.1:ℝ)
    nlinarith
  let a₀ : PolarTrace := ((parentRaw negative c d q.1).1,
    (⟨parentDeficit negative c d q.1,hx,q.2⟩,(parentRaw negative c d q.1).2.2))
  have hq : smallParentTrace negative c d a₀ = q := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      rfl
    · exact ht
  refine ⟨a₀,hq,(BoundaryTubeMarking.isClosedEmbedding_attachMap negative).injective ?_⟩
  exact (smallParentCoordinates_trace negative c d a₀).symm.trans
    ((congrArg (smallParentCoordinates negative c d) hq).trans h.symm)

end Poincare4D.ActualAttachmentEdge
