import ActualFirstSuccessorAdjunction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open DifferentialGeometry.Topology.Homotopy (StrongDeformationRetract)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkParentReplacement (inclusion projection)
open FiniteChildrenCollarAbsorption (outerMap)
open FiniteChildTraceHomotopy (componentConstants traceHomotopy)
open FiniteKinkCoreGraph (PinchedInterval)

section Tracks

variable {A B P P' : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace P] [TopologicalSpace P']
  {i : C(A,B)} {f : C(A,P)}

/-- A point on a specified cylinder fiber, or in the whole parent leg. -/
private def onFiberOrParent (i : C(A,B)) (f : C(A,P)) (a : A) (x : Span i f) : Prop :=
  (∃ p, x = lower i f p) ∨ (∃ t, x = cell i f (mappingCylinderProduct i (a,t)))

private theorem moveParent_tracks {g : C(A,P)} (H : f.Homotopy g) (a : A) (x : Span i f)
    (hx : onFiberOrParent i f a x) :
    onFiberOrParent i g a (HomotopicParentAttachment.spanEquiv i H x) := by
  rcases hx with ⟨p,rfl⟩ | ⟨t,rfl⟩
  · exact Or.inl ⟨p,rfl⟩
  · change onFiberOrParent i g a
      (HomotopicParentAttachment.map i H (cell i f (mappingCylinderProduct i (a,t))))
    rw [HomotopicParentAttachment.map_product,Homotopy.trans_apply]
    split_ifs with h
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl ⟨_,rfl⟩

private theorem retractParent_tracks {G : Set P} (D : StrongDeformationRetract G)
    (a : A) (x : Span i f) (hx : onFiberOrParent i f a x) :
    onFiberOrParent i (ParentSDRReplacement.marking D f) a
      (ParentSDRReplacement.spanEquiv D i f x) := by
  have hy := moveParent_tracks (ParentSDRReplacement.attachingHomotopy D f) a x hx
  rcases hy with ⟨p,hp⟩ | ⟨t,ht⟩
  · exact Or.inl ⟨D.retraction p,congrArg
      (ParentSDRAttachment.spanEquiv D i (ParentSDRReplacement.marking D f)) hp⟩
  · exact Or.inr ⟨t,congrArg
      (ParentSDRAttachment.spanEquiv D i (ParentSDRReplacement.marking D f)) ht⟩

private theorem homeoParent_tracks (e : P ≃ₜ P') (a : A) (x : Span i f)
    (hx : onFiberOrParent i f a x) :
    onFiberOrParent i ((e : C(P,P')).comp f) a (SpanParentHomeomorph.homeomorph i f e x) := by
  rcases hx with ⟨p,rfl⟩ | ⟨t,rfl⟩
  · exact Or.inl ⟨e p,rfl⟩
  · exact Or.inr ⟨t,rfl⟩

private theorem moveChild_tracks {j : C(A,B)} (H : i.Homotopy j) (a : A) (x : Span i f)
    (hx : onFiberOrParent i f a x) :
    onFiberOrParent j f a (HomotopicChildAttachment.spanEquiv H f x) ∨
      ∃ u : I, HomotopicChildAttachment.spanEquiv H f x =
        cell j f (mappingCylinderOriginal j (H (u,a))) := by
  rcases hx with ⟨p,rfl⟩ | ⟨t,rfl⟩
  · exact Or.inl (Or.inl ⟨p,rfl⟩)
  · have he : HomotopicChildAttachment.spanEquiv H f (cell i f (mappingCylinderProduct i (a,t))) =
      DoubleCylinderHomotopyEquiv.flip f j (HomotopicParentAttachment.map f H (cell f i
        (mappingCylinderProduct f (a,unitInterval.symm t)))) := rfl
    rw [he,HomotopicParentAttachment.map_product,Homotopy.trans_apply]
    split_ifs with h
    · exact Or.inl (Or.inr ⟨_,rfl⟩)
    · exact Or.inr ⟨_,rfl⟩

end Tracks

variable (T : LevelTree) (v : Vertex T 6)

private def firstGraphEquivTransport (g : C(FirstTrace T v,PinchedInterval (T.kinkCount 6 v)))
    (h : FiniteKinkParentReplacement.pinchedMark (T.sign 6 v)
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) = g) :
    FirstMovedSpan T v ≃ₕ Span (outerMap (FirstSign T v)) g := by
  cases h
  exact FiniteKinkParentReplacement.spanEquiv (T.sign 6 v) (outerMap (FirstSign T v))
    ((inclusion (T.sign 6 v)).comp (firstGraphMark T v))

private theorem firstGraphEquivTransport_tracks
    (g : C(FirstTrace T v,PinchedInterval (T.kinkCount 6 v)))
    (h : FiniteKinkParentReplacement.pinchedMark (T.sign 6 v)
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) = g)
    (a : FirstTrace T v) (x : FirstMovedSpan T v)
    (hx : onFiberOrParent (outerMap (FirstSign T v))
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) a x) :
    onFiberOrParent (outerMap (FirstSign T v)) g a (firstGraphEquivTransport T v g h x) := by
  cases h
  let s := T.sign 6 v
  let D := FiniteKinkRetraction.strongDeformationRetractActualCore s
  let E := FiniteKinkCoreGraph.strongDeformationRetractGraph s
  exact homeoParent_tracks (FiniteKinkCoreGraph.intervalQuotientHomeomorph s).symm _ _
    (retractParent_tracks E _ _ (retractParent_tracks D a x hx))

private theorem firstGraphSpanEquiv_tracks (a : FirstTrace T v) (x : FirstMovedSpan T v)
    (hx : onFiberOrParent (outerMap (FirstSign T v))
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) a x) :
    onFiberOrParent (outerMap (FirstSign T v)) (firstGraphMark T v) a (firstGraphSpanEquiv T v x) := by
  have h : FiniteKinkParentReplacement.pinchedMark (T.sign 6 v)
      ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) = firstGraphMark T v :=
    ContinuousMap.ext fun a => FiniteParentTraceHomotopy.projection_inclusion (T.sign 6 v)
      (firstGraphMark T v a)
  change onFiberOrParent (outerMap (FirstSign T v)) (firstGraphMark T v) a
    (firstGraphEquivTransport T v (firstGraphMark T v) h x)
  exact firstGraphEquivTransport_tracks T v _ h a x hx

def firstCollarMark (w : BranchVertex T v 1) : FirstTrace T v :=
  ⟨w,axisMark (FirstCount T v w)⟩

/-- The actual child end motion retains both the sign and the chosen outer-axis point. -/
def firstChildAxisTrack (w : BranchVertex T v 1) : C(I,FirstNormalizedSpan T v) :=
  ((cell (componentConstants (FirstSign T v)) (firstGraphMark T v)).comp
      (mappingCylinderOriginal (componentConstants (FirstSign T v)))).comp
    ((traceHomotopy (FirstSign T v)).toContinuousMap.comp
      ⟨fun t => (t,firstCollarMark T v w),continuous_id.prodMk continuous_const⟩)

/-- No points of the normalized image of the marked collar are unaccounted
for. The child motion is kept as an actual path, even when it crosses
pinched vertices in the child graph. -/
theorem firstEmbeddedNormalizedMap_collar_tracks (w : BranchVertex T v 1) (t : I) :
    firstEmbeddedNormalizedMap T v (firstSuccessorCollarCell T v w t) ∈
      range (firstFilledParentMap T v) ∪ range (firstChildAxisTrack T v w) := by
  let i := outerMap (FirstSign T v)
  let j := componentConstants (FirstSign T v)
  let g := firstGraphMark T v
  let a := firstCollarMark T v w
  let x := cell i (firstParentMark T v) (mappingCylinderProduct i (a,t))
  have h₁ := moveParent_tracks (firstParentMotion T v) a x (Or.inr ⟨t,rfl⟩)
  have h₂ := firstGraphSpanEquiv_tracks T v a _ h₁
  have h₃ := moveChild_tracks (traceHomotopy (FirstSign T v)) a _ h₂
  rw [firstEmbeddedNormalizedMap_collar]
  rcases h₃ with (⟨p,hp⟩ | ⟨r,hr⟩) | ⟨u,hu⟩
  · exact Or.inl ⟨lower (firstTraceIndex T v) g p,hp.symm⟩
  · exact Or.inl ⟨cell (firstTraceIndex T v) g
      (mappingCylinderProduct (firstTraceIndex T v) (a,r)),hr.symm⟩
  · exact Or.inr ⟨u,hu.symm⟩

private theorem axisChildMotion_in_graph {n : ℕ} (sgn : Fin n → Bool) (u : I) :
    ∃ z : PinchedInterval n,
      FiniteChildTraceHomotopy.outerHomotopy sgn (u,axisMark n) = inclusion sgn z := by
  unfold FiniteChildTraceHomotopy.outerHomotopy
  rw [Homotopy.trans_apply]
  split_ifs with h
  · refine ⟨axisGraphEndpoint sgn,?_⟩
    rw [axisGraphEndpoint_read]
    change FiniteKinkPlumbing.outerMark sgn
      ((axisMark n).1,FiniteChildTraceHomotopy.normalAt _ GlobalPlumbingCore.normalZero) = _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [axisMark,FiniteChildTraceHomotopy.normalAt,GlobalPlumbingCore.normalZero]
  · let t : I := ⟨2 * (u : ℝ) - 1,by linarith [u.2.1],by linarith [u.2.2]⟩
    let r := FiniteKinkPorts.outerRadius n
    let a : FiniteKinkCoreGraph.AxisInterval n :=
      ⟨(1-(t:ℝ))*r,by
        have hr := FiniteKinkPorts.outerRadius_pos n
        have h₁ := mul_nonneg (sub_nonneg.mpr t.2.2) hr.le
        have h₂ := mul_nonneg t.2.1 hr.le
        exact ⟨by linarith,by linarith⟩⟩
    refine ⟨FiniteKinkFundamentalGroup.quotientMap n a,?_⟩
    change FiniteKinkCore.coreDisk sgn
      (FiniteOuterCoordinates.sourceCell n ((FiniteOuterCoordinates.sourceCell n).symm
        (FiniteChildTraceHomotopy.sourceRadial n t (axisMark n).1))) =
      FiniteKinkCore.coreDisk sgn (FiniteKinkCoreGraph.axisInclusion n a)
    rw [Homeomorph.apply_symm_apply]
    apply congrArg (FiniteKinkCore.coreDisk sgn)
    apply Subtype.ext
    change (1-(t:ℝ)) • ((r:ℝ):ℂ) = (((1-(t:ℝ))*r:ℝ):ℂ)
    simp [Complex.real_smul]

theorem firstChildAxisTrack_graph (w : BranchVertex T v 1) (t : I) :
    ∃ z : PinchedInterval (FirstCount T v w),
      firstChildAxisTrack T v w t =
        firstEmbeddedNormalizedMap T v (firstSuccessorGraphCell T v ⟨w,z⟩) := by
  obtain ⟨z,hz⟩ := axisChildMotion_in_graph (FirstSign T v w) t
  refine ⟨z,?_⟩
  rw [firstEmbeddedNormalizedMap_graph]
  change cell (componentConstants (FirstSign T v)) (firstGraphMark T v)
    (mappingCylinderOriginal (componentConstants (FirstSign T v))
      (traceHomotopy (FirstSign T v) (t,firstCollarMark T v w))) = _
  rw [firstCollarMark,FiniteChildTraceHomotopy.traceHomotopy_apply, hz]

end Poincare4D.ActualMitosis
