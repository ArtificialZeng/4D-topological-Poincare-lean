import ActualEnlargedTailRelativeCollapse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualRelativeHalfhandlePairQuotient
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


/-- Source bottom marking is defined GEOMETRICALLY before the quotient:
old points on the literal physical bottom, bottom branches at zero inward
normal clock, and NO top-branch points. It is not a preimage under h. -/
def bottomMarkedTotal : TotalSpace F → Prop
  | Sum.inl a => a.val ∈ range (bottom (U:Set P))
  | Sum.inr ⟨Sum.inl _,z⟩ => (z.2:ℝ) = 0
  | Sum.inr ⟨Sum.inr _,_⟩ => False

/-- Independent symmetric top marking, with genuine U-valued top points. -/
def topMarkedTotal : TotalSpace F → Prop
  | Sum.inl a => a.val ∈ range (top (U:Set P))
  | Sum.inr ⟨Sum.inl _,_⟩ => False
  | Sum.inr ⟨Sum.inr _,z⟩ => (z.2:ℝ) = 0

/-- The actual calibrated physical-end iff proves the source interpretation,
including the entire WHOLE domain and the opposite-end exclusion. -/
theorem bottomMarkedTotal_iff_actual (x : TotalSpace F) :
    bottomMarkedTotal F x ↔ totalMap F x ∈ range (bottom (U:Set P)) := by
  cases x with
  | inl a => rfl
  | inr p =>
    rcases p with ⟨s,z⟩
    cases s with
    | inl i => exact ((F.Sb i).calibrated.mem_bottom_iff z).symm
    | inr j =>
      exact ⟨False.elim,fun h => (F.St j).calibrated.not_bottom z h⟩

/-- The SAME actual top interpretation. No arbitrary native chart is assumed
to preserve physical time outside its proved WHOLE model domain. -/
theorem topMarkedTotal_iff_actual (x : TotalSpace F) :
    topMarkedTotal F x ↔ totalMap F x ∈ range (top (U:Set P)) := by
  cases x with
  | inl a => rfl
  | inr p =>
    rcases p with ⟨s,z⟩
    cases s with
    | inl i =>
      exact ⟨False.elim,fun h => (F.Sb i).calibrated.not_top z h⟩
    | inr j => exact ((F.St j).calibrated.mem_top_iff z).symm

/-- Genuine two-foot gluing preserves the independently defined bottom mark. -/
theorem bottomMarkedTotal_glueRel_iff {x y : TotalSpace F} (h : glueRel F x y) :
    bottomMarkedTotal F x ↔ bottomMarkedTotal F y := by
  rw [bottomMarkedTotal_iff_actual F x,bottomMarkedTotal_iff_actual F y,
    glueRel_totalMap_eq F h]

/-- Genuine two-foot gluing preserves the independently defined top mark. -/
theorem topMarkedTotal_glueRel_iff {x y : TotalSpace F} (h : glueRel F x y) :
    topMarkedTotal F x ↔ topMarkedTotal F y := by
  rw [topMarkedTotal_iff_actual F x,topMarkedTotal_iff_actual F y,
    glueRel_totalMap_eq F h]

/-- Actual bottom saturation under the ORIGINAL EqvGen of geometric feet. -/
theorem bottomMarkedTotal_eqvGen_iff {x y : TotalSpace F}
    (h : Relation.EqvGen (glueRel F) x y) : bottomMarkedTotal F x ↔ bottomMarkedTotal F y := by
  induction h with
  | rel x y h => exact bottomMarkedTotal_glueRel_iff F h
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Actual top saturation under the SAME original relation. -/
theorem topMarkedTotal_eqvGen_iff {x y : TotalSpace F}
    (h : Relation.EqvGen (glueRel F) x y) : topMarkedTotal F x ↔ topMarkedTotal F y := by
  induction h with
  | rel x y h => exact topMarkedTotal_glueRel_iff F h
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Quotient bottom mark is LIFTED FROM THE GEOMETRIC SOURCE predicate, using
its already-proved saturation. It is not defined by the desired homeomorphism. -/
def bottomMarkedQuotient : Quotient (glueSetoid F) → Prop :=
  Quotient.lift (bottomMarkedTotal F) (fun _ _ h =>
    propext (bottomMarkedTotal_eqvGen_iff F h))

/-- Independent top quotient mark via the SAME original geometric quotient. -/
def topMarkedQuotient : Quotient (glueSetoid F) → Prop :=
  Quotient.lift (topMarkedTotal F) (fun _ _ h =>
    propext (topMarkedTotal_eqvGen_iff F h))

@[simp] theorem bottomMarkedQuotient_mk (x : TotalSpace F) :
    bottomMarkedQuotient F (Quotient.mk (glueSetoid F) x) ↔ bottomMarkedTotal F x := Iff.rfl

@[simp] theorem topMarkedQuotient_mk (x : TotalSpace F) :
    topMarkedQuotient F (Quotient.mk (glueSetoid F) x) ↔ topMarkedTotal F x := Iff.rfl

/-- Exact bottom interpretation under the SAME original h, now a THEOREM. -/
theorem bottomMarkedQuotient_iff_actual (q : Quotient (glueSetoid F)) :
    bottomMarkedQuotient F q ↔
      ((glueHomeomorph F) q).val ∈ range (bottom (U:Set P)) := by
  refine Quotient.inductionOn q ?_
  intro x
  change bottomMarkedTotal F x ↔
    ((glueHomeomorph F) (Quotient.mk (glueSetoid F) x)).val ∈ range (bottom (U:Set P))
  have hval : ((glueHomeomorph F) (Quotient.mk (glueSetoid F) x)).val = totalMap F x := by
    cases x <;> rfl
  rw [hval]
  exact bottomMarkedTotal_iff_actual F x

/-- The SAME h simultaneously proves the exact top interpretation. -/
theorem topMarkedQuotient_iff_actual (q : Quotient (glueSetoid F)) :
    topMarkedQuotient F q ↔
      ((glueHomeomorph F) q).val ∈ range (top (U:Set P)) := by
  refine Quotient.inductionOn q ?_
  intro x
  change topMarkedTotal F x ↔
    ((glueHomeomorph F) (Quotient.mk (glueSetoid F) x)).val ∈ range (top (U:Set P))
  have hval : ((glueHomeomorph F) (Quotient.mk (glueSetoid F) x)).val = totalMap F x := by
    cases x <;> rfl
  rw [hval]
  exact topMarkedTotal_iff_actual F x

end Poincare4D.ActualRelativeHalfhandlePairQuotient
