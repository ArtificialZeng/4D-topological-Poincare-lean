import ActualPhysicalBaseQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualPhysicalBaseAdjunction
open ActualRelativeHalfhandlePairQuotient
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


/-- Literal inclusion of the independently defined bottom base source in the
SAME 5D source: old original physical points, or SAME base labels at inward
clock zero. -/
def bottomSourceIntoWhole : BottomSource F → TotalSpace F
  | Sum.inl p => Sum.inl ⟨bottom (U:Set P) p.val,p.property⟩
  | Sum.inr z => Sum.inr (bottomLabelsIntoWhole F z)

def topSourceIntoWhole : TopSource F → TotalSpace F
  | Sum.inl p => Sum.inl ⟨top (U:Set P) p.val,p.property⟩
  | Sum.inr z => Sum.inr (topLabelsIntoWhole F z)

theorem continuous_bottomSourceIntoWhole : Continuous (bottomSourceIntoWhole F) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_inl.comp
      (((bottom (U:Set P)).continuous.comp continuous_subtype_val).subtype_mk _)
  · apply continuous_inr.comp
    apply continuous_sigma
    intro i
    change Continuous (fun z : ClosedArcTubeDomain (F.Sb i).calibrated.base.radius =>
      (⟨Sum.inl i,(z,(0:I))⟩ : Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s)))
    exact (continuous_sigmaMk (i:=Sum.inl i)).comp (continuous_id.prodMk continuous_const)

theorem continuous_topSourceIntoWhole : Continuous (topSourceIntoWhole F) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_inl.comp
      (((top (U:Set P)).continuous.comp continuous_subtype_val).subtype_mk _)
  · apply continuous_inr.comp
    apply continuous_sigma
    intro i
    change Continuous (fun z : ClosedArcTubeDomain (F.St i).calibrated.base.radius =>
      (⟨Sum.inr i,(z,(0:I))⟩ : Σ s : Sum Ib Jt, WholeHalfHandleDomain (handleRadius F s)))
    exact (continuous_sigmaMk (i:=Sum.inr i)).comp (continuous_id.prodMk continuous_const)

/-- Entire-base source square, PRIOR to either quotient. -/
theorem bottom_source_square (x : BottomSource F) :
    totalMap F (bottomSourceIntoWhole F x) = bottom (U:Set P) (bottomComparison F x) := by
  cases x with
  | inl p => rfl
  | inr z => exact (F.Sb z.1).calibrated.zero z.2

theorem top_source_square (x : TopSource F) :
    totalMap F (topSourceIntoWhole F x) = top (U:Set P) (topComparison F x) := by
  cases x with
  | inl p => rfl
  | inr z => exact (F.St z.1).calibrated.zero z.2

/-- Each genuine base two-foot identification is an actual identification in
DS144's ORIGINAL geometric whole relation, not only equal physical values. -/
theorem bottom_relation_into_whole {x y : BottomSource F} (h : bottomRelation F x y) :
    glueRel F (bottomSourceIntoWhole F x) (bottomSourceIntoWhole F y) := by
  rcases h with ⟨a,⟨i,z⟩,hfeet,ha,rfl,rfl⟩
  refine ⟨⟨bottom (U:Set P) a.val,a.property⟩,Sum.inl i,(z,(0:I)),hfeet,?_,rfl,rfl⟩
  change bottom (U:Set P) a.val = (F.Sb i).calibrated.map (z,(0:I))
  rw [(F.Sb i).calibrated.zero]
  exact congrArg (bottom (U:Set P)) ha

theorem top_relation_into_whole {x y : TopSource F} (h : topRelation F x y) :
    glueRel F (topSourceIntoWhole F x) (topSourceIntoWhole F y) := by
  rcases h with ⟨a,⟨j,z⟩,hfeet,ha,rfl,rfl⟩
  refine ⟨⟨top (U:Set P) a.val,a.property⟩,Sum.inr j,(z,(0:I)),hfeet,?_,rfl,rfl⟩
  change top (U:Set P) a.val = (F.St j).calibrated.map (z,(0:I))
  rw [(F.St j).calibrated.zero]
  exact congrArg (top (U:Set P)) ha

/-- The map between quotient spaces is defined by the REAL source inclusion. -/
def bottomQuotientIntoWhole : Quotient (bottomSetoid F) → Quotient (glueSetoid F) :=
  Quotient.map (bottomSourceIntoWhole F) (fun x y h =>
    (eqvGen_glue_iff F _ _).mpr (by
      rw [bottom_source_square,bottom_source_square]
      exact congrArg (bottom (U:Set P)) ((bottom_eqvGen_iff F x y).mp h)))

def topQuotientIntoWhole : Quotient (topSetoid F) → Quotient (glueSetoid F) :=
  Quotient.map (topSourceIntoWhole F) (fun x y h =>
    (eqvGen_glue_iff F _ _).mpr (by
      rw [top_source_square,top_source_square]
      exact congrArg (top (U:Set P)) ((top_eqvGen_iff F x y).mp h)))

theorem bottomQuotientIntoWhole_marked (q : Quotient (bottomSetoid F)) :
    bottomMarkedQuotient F (bottomQuotientIntoWhole F q) := by
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl p => exact ⟨p.val,rfl⟩
  | inr z => rfl

theorem topQuotientIntoWhole_marked (q : Quotient (topSetoid F)) :
    topMarkedQuotient F (topQuotientIntoWhole F q) := by
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl p => exact ⟨p.val,rfl⟩
  | inr z => rfl

/-- Restriction to marked Q is justified by the PROVED source marking. -/
def bottomIntoMarked (q : Quotient (bottomSetoid F)) :
    {q : Quotient (glueSetoid F) // bottomMarkedQuotient F q} :=
  ⟨bottomQuotientIntoWhole F q,bottomQuotientIntoWhole_marked F q⟩

def topIntoMarked (q : Quotient (topSetoid F)) :
    {q : Quotient (glueSetoid F) // topMarkedQuotient F q} :=
  ⟨topQuotientIntoWhole F q,topQuotientIntoWhole_marked F q⟩

/-- The separate 4D adjunction and the marked ORIGINAL 5D quotient identify
EVERY point of the same physical bottom trace identically. -/
theorem bottom_marked_square (q : Quotient (bottomSetoid F)) :
    markedBottomPhysicalHomeomorph F (bottomIntoMarked F q) = bottomBaseHomeomorph F q := by
  apply Subtype.ext
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl p => exact markedBottomPhysicalHomeomorph_old F p.val p.property
  | inr z => exact markedBottomPhysicalHomeomorph_base F z.1 z.2

theorem top_marked_square (q : Quotient (topSetoid F)) :
    markedTopPhysicalHomeomorph F (topIntoMarked F q) = topBaseHomeomorph F q := by
  apply Subtype.ext
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl p => exact markedTopPhysicalHomeomorph_old F p.val p.property
  | inr z => exact markedTopPhysicalHomeomorph_base F z.1 z.2

/-- The actual source-induced comparison to marked Q is a homeomorphism.
Its topology follows from the TWO proved homeomorphisms and their exact
commuting square; no closed-subset restriction of a quotient is assumed. -/
def bottomBaseMarkedHomeomorph : Quotient (bottomSetoid F) ≃ₜ
    {q : Quotient (glueSetoid F) // bottomMarkedQuotient F q} :=
  (bottomBaseHomeomorph F).trans (markedBottomPhysicalHomeomorph F).symm

def topBaseMarkedHomeomorph : Quotient (topSetoid F) ≃ₜ
    {q : Quotient (glueSetoid F) // topMarkedQuotient F q} :=
  (topBaseHomeomorph F).trans (markedTopPhysicalHomeomorph F).symm

theorem bottomBaseMarkedHomeomorph_eq (q : Quotient (bottomSetoid F)) :
    bottomBaseMarkedHomeomorph F q = bottomIntoMarked F q := by
  apply (markedBottomPhysicalHomeomorph F).injective
  exact ((markedBottomPhysicalHomeomorph F).apply_symm_apply _).trans
    (bottom_marked_square F q).symm

theorem topBaseMarkedHomeomorph_eq (q : Quotient (topSetoid F)) :
    topBaseMarkedHomeomorph F q = topIntoMarked F q := by
  apply (markedTopPhysicalHomeomorph F).injective
  exact ((markedTopPhysicalHomeomorph F).apply_symm_apply _).trans
    (top_marked_square F q).symm

theorem continuous_bottomIntoMarked : Continuous (bottomIntoMarked F) := by
  have h : bottomIntoMarked F = bottomBaseMarkedHomeomorph F :=
    funext (fun q => (bottomBaseMarkedHomeomorph_eq F q).symm)
  rw [h]
  exact (bottomBaseMarkedHomeomorph F).continuous

theorem continuous_topIntoMarked : Continuous (topIntoMarked F) := by
  have h : topIntoMarked F = topBaseMarkedHomeomorph F :=
    funext (fun q => (topBaseMarkedHomeomorph_eq F q).symm)
  rw [h]
  exact (topBaseMarkedHomeomorph F).continuous

/-- The actual 5D h and the independently built 4D quotient commute in literal
W, not merely after replacing either quotient or changing its source maps. -/
theorem bottom_ambient_square (q : Quotient (bottomSetoid F)) :
    ((glueHomeomorph F) (bottomQuotientIntoWhole F q)).val =
      bottom (U:Set P) (bottomBaseHomeomorph F q).val := by
  refine Quotient.inductionOn q ?_
  intro x
  change totalMap F (bottomSourceIntoWhole F x) = bottom (U:Set P) (bottomComparison F x)
  exact bottom_source_square F x

theorem top_ambient_square (q : Quotient (topSetoid F)) :
    ((glueHomeomorph F) (topQuotientIntoWhole F q)).val =
      top (U:Set P) (topBaseHomeomorph F q).val := by
  refine Quotient.inductionOn q ?_
  intro x
  change totalMap F (topSourceIntoWhole F x) = top (U:Set P) (topComparison F x)
  exact top_source_square F x

end Poincare4D.ActualPhysicalBaseAdjunction
