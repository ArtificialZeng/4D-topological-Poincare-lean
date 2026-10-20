import ActualPhysicalBaseComparison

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


/-- Independent geometric relation on the ACTUAL bottom 4D source. -/
def bottomRelation : BottomSource F → BottomSource F → Prop :=
  ClosedFeet.relation (bottomOld (R:=R) (m:=m)) (bottomBaseMap F) (bottomFeet F)
/-- Independent actual top two-foot relation, staying U-valued. -/
def topRelation : TopSource F → TopSource F → Prop :=
  ClosedFeet.relation (topOld (R:=R) (m:=m)) (topBaseMap F) (topFeet F)

def bottomSetoid : Setoid (BottomSource F) := Relation.EqvGen.setoid (bottomRelation F)
def topSetoid : Setoid (TopSource F) := Relation.EqvGen.setoid (topRelation F)

/-- Exact kernel is proved from actual base disjointness and actual two-foot
intersection laws; it is not the definition of the attachment. -/
theorem bottom_eqvGen_iff (x y : BottomSource F) :
    Relation.EqvGen (bottomRelation F) x y ↔ bottomComparison F x = bottomComparison F y :=
  ClosedFeet.eqvGen_iff bottomOld (bottomBaseMap F) (bottomFeet F)
    (bottomBaseMap_injective F) (bottomBaseMap_mem_old_iff F) x y

theorem top_eqvGen_iff (x y : TopSource F) :
    Relation.EqvGen (topRelation F) x y ↔ topComparison F x = topComparison F y :=
  ClosedFeet.eqvGen_iff topOld (topBaseMap F) (topFeet F)
    (topBaseMap_injective F) (topBaseMap_mem_old_iff F) x y

/-- The genuine actual bottom 4D adjunction has EXACTLY the quotient topology
of its actual physical trace, via a directly proved closed comparison. -/
def bottomBaseHomeomorph : Quotient (bottomSetoid F) ≃ₜ physicalBottomTrace F :=
  (ClosedFeet.homeomorph bottomOld (bottomBaseMap F) (bottomFeet F)
    (bottomOld_closed (R:=R) (m:=m)) (continuous_bottomBaseMap F)
    (bottomBaseMap_injective F) (bottomBaseMap_mem_old_iff F)).trans
    (Homeomorph.setCongr (range_bottomComparison F))

/-- Symmetric true 4D top adjunction, with the SAME original top bases. -/
def topBaseHomeomorph : Quotient (topSetoid F) ≃ₜ physicalTopTrace F :=
  (ClosedFeet.homeomorph topOld (topBaseMap F) (topFeet F)
    (topOld_closed (R:=R) (m:=m)) (continuous_topBaseMap F)
    (topBaseMap_injective F) (topBaseMap_mem_old_iff F)).trans
    (Homeomorph.setCongr (range_topComparison F))

@[simp] theorem bottomBaseHomeomorph_mk_val (x : BottomSource F) :
    (bottomBaseHomeomorph F (Quotient.mk _ x)).val = bottomComparison F x := rfl
@[simp] theorem topBaseHomeomorph_mk_val (x : TopSource F) :
    (topBaseHomeomorph F (Quotient.mk _ x)).val = topComparison F x := rfl

/-- Original old physical points are preserved literally. -/
@[simp] theorem bottomBaseHomeomorph_old (p : bottomOld (R:=R) (m:=m)) :
    (bottomBaseHomeomorph F (Quotient.mk _ (Sum.inl p))).val = p.val := rfl
@[simp] theorem topBaseHomeomorph_old (p : topOld (R:=R) (m:=m)) :
    (topBaseHomeomorph F (Quotient.mk _ (Sum.inl p))).val = p.val := rfl

/-- Every point of every ENTIRE actual base, including both full foot disks,
has precisely its original calibrated base map as its physical value. -/
@[simp] theorem bottomBaseHomeomorph_base (i : Ib)
    (z : ClosedArcTubeDomain (F.Sb i).calibrated.base.radius) :
    (bottomBaseHomeomorph F (Quotient.mk _ (Sum.inr ⟨i,z⟩))).val =
      (F.Sb i).calibrated.base.map z := rfl
@[simp] theorem topBaseHomeomorph_base (j : Jt)
    (z : ClosedArcTubeDomain (F.St j).calibrated.base.radius) :
    (topBaseHomeomorph F (Quotient.mk _ (Sum.inr ⟨j,z⟩))).val =
      (F.St j).calibrated.base.map z := rfl

/-- Explicit comparison TO the actual bottom physical trace. -/
def bottomToTrace (x : BottomSource F) : physicalBottomTrace F :=
  ⟨bottomComparison F x,by rw [← range_bottomComparison F]; exact mem_range_self x⟩
def topToTrace (x : TopSource F) : physicalTopTrace F :=
  ⟨topComparison F x,by rw [← range_topComparison F]; exact mem_range_self x⟩

theorem continuous_bottomToTrace : Continuous (bottomToTrace F) :=
  (continuous_bottomComparison F).subtype_mk _
theorem continuous_topToTrace : Continuous (topToTrace F) :=
  (continuous_topComparison F).subtype_mk _
theorem isClosedMap_bottomToTrace : IsClosedMap (bottomToTrace F) :=
  (isClosedMap_bottomComparison F).subtype_mk _
theorem isClosedMap_topToTrace : IsClosedMap (topToTrace F) :=
  (isClosedMap_topComparison F).subtype_mk _

theorem bottomToTrace_surjective : Surjective (bottomToTrace F) := by
  intro p
  have hp : p.val ∈ range (bottomComparison F) := by
    rw [range_bottomComparison F]
    exact p.property
  obtain ⟨x,hx⟩ := hp
  exact ⟨x,Subtype.ext hx⟩
theorem topToTrace_surjective : Surjective (topToTrace F) := by
  intro p
  have hp : p.val ∈ range (topComparison F) := by
    rw [range_topComparison F]
    exact p.property
  obtain ⟨x,hx⟩ := hp
  exact ⟨x,Subtype.ext hx⟩

/-- The source-to-physical-trace map is genuinely quotient, with continuity,
closedness and surjectivity all separately proved. -/
theorem bottomToTrace_isQuotientMap : IsQuotientMap (bottomToTrace F) :=
  (isClosedMap_bottomToTrace F).isQuotientMap (continuous_bottomToTrace F)
    (bottomToTrace_surjective F)
theorem topToTrace_isQuotientMap : IsQuotientMap (topToTrace F) :=
  (isClosedMap_topToTrace F).isQuotientMap (continuous_topToTrace F)
    (topToTrace_surjective F)

end Poincare4D.ActualPhysicalBaseAdjunction
