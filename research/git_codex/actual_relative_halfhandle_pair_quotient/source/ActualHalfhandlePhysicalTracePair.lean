import ActualHalfhandleMarkedPair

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


/-- The actual physical bottom trace as a literal subset of original P. -/
def physicalBottomTrace : Set P :=
  bottom (U:Set P) ⁻¹' Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)

/-- The actual physical top trace as a literal subset of original U. -/
def physicalTopTrace : Set U :=
  top (U:Set P) ⁻¹' Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)

omit [Fintype Ib] [Fintype Jt] in
/-- On the literal bottom trace the ORIGINAL R retraction is inverse to the
original physical inclusion. No new inverse certificate is supplied. -/
theorem bottom_trace_canonical (y : actualBottomTrace F) :
    bottom (U:Set P) (R.bottom_retraction y.val.val) = y.val.val := by
  obtain ⟨p,hp⟩ := y.property
  rw [← hp]
  exact congrArg (bottom (U:Set P)) (DFunLike.congr_fun R.bottom_retracts p)

omit [Fintype Ib] [Fintype Jt] in
/-- Exact original top inverse, staying U-valued. -/
theorem top_trace_canonical (y : actualTopTrace F) :
    top (U:Set P) (R.top_retraction y.val.val) = y.val.val := by
  obtain ⟨p,hp⟩ := y.property
  rw [← hp]
  exact congrArg (top (U:Set P)) (DFunLike.congr_fun R.top_retracts p)

/-- Literal bottom-trace-in-Aplus is homeomorphic to its ACTUAL P-valued
physical preimage trace, via the original inclusion/retraction only. -/
def bottomTracePhysicalHomeomorph : actualBottomTrace F ≃ₜ physicalBottomTrace F where
  toFun y := ⟨R.bottom_retraction y.val.val,by
    change bottom (U:Set P) (R.bottom_retraction y.val.val) ∈
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)
    rw [bottom_trace_canonical F y]
    exact y.val.property⟩
  invFun p := ⟨⟨bottom (U:Set P) p.val,p.property⟩,⟨p.val,rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact bottom_trace_canonical F y
  right_inv p := by
    apply Subtype.ext
    exact DFunLike.congr_fun R.bottom_retracts p.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact R.bottom_retraction.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (bottom (U:Set P)).continuous.comp continuous_subtype_val

/-- Symmetric actual U-valued top-trace identification, SAME original R. -/
def topTracePhysicalHomeomorph : actualTopTrace F ≃ₜ physicalTopTrace F where
  toFun y := ⟨R.top_retraction y.val.val,by
    change top (U:Set P) (R.top_retraction y.val.val) ∈
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)
    rw [top_trace_canonical F y]
    exact y.val.property⟩
  invFun p := ⟨⟨top (U:Set P) p.val,p.property⟩,⟨p.val,rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact top_trace_canonical F y
  right_inv p := by
    apply Subtype.ext
    exact DFunLike.congr_fun R.top_retracts p.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact R.top_retraction.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (top (U:Set P)).continuous.comp continuous_subtype_val

/-- Source-defined marked quotient to ACTUAL four-dimensional bottom trace.
The underlying five-dimensional quotient/h is still the SAME original one. -/
def markedBottomPhysicalHomeomorph :
    {q : Quotient (glueSetoid F) // bottomMarkedQuotient F q} ≃ₜ physicalBottomTrace F :=
  (markedBottomHomeomorph F).trans (bottomTracePhysicalHomeomorph F)

/-- Source-defined marked quotient to ACTUAL U-valued four-dimensional top trace. -/
def markedTopPhysicalHomeomorph :
    {q : Quotient (glueSetoid F) // topMarkedQuotient F q} ≃ₜ physicalTopTrace F :=
  (markedTopHomeomorph F).trans (topTracePhysicalHomeomorph F)

/-- Original old bottom physical points are preserved POINTWISE. -/
theorem markedBottomPhysicalHomeomorph_old (p : P)
    (hp : bottom (U:Set P) p ∈ Aold R m) :
    (markedBottomPhysicalHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inl ⟨bottom (U:Set P) p,hp⟩),
        by exact ⟨p,rfl⟩⟩).val = p :=
  DFunLike.congr_fun R.bottom_retracts p

/-- Original old top physical points are preserved POINTWISE, as U-points. -/
theorem markedTopPhysicalHomeomorph_old (p : U)
    (hp : top (U:Set P) p ∈ Aold R m) :
    (markedTopPhysicalHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inl ⟨top (U:Set P) p,hp⟩),
        by exact ⟨p,rfl⟩⟩).val = p :=
  DFunLike.congr_fun R.top_retracts p

/-- Entire ACTUAL bottom 4D base label, normal clock zero, has the exact SAME
base-map value in physical P; original radius and labels are retained. -/
theorem markedBottomPhysicalHomeomorph_base (i : Ib)
    (z : ClosedArcTubeDomain (F.Sb i).calibrated.base.radius) :
    (markedBottomPhysicalHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inr ⟨Sum.inl i,(z,(0:I))⟩),by rfl⟩).val =
      (F.Sb i).calibrated.base.map z := by
  change R.bottom_retraction ((F.Sb i).calibrated.map (z,(0:I))) = _
  rw [(F.Sb i).calibrated.zero z]
  exact DFunLike.congr_fun R.bottom_retracts _

/-- Entire ACTUAL top 4D base label is mapped to SAME U-valued base map. -/
theorem markedTopPhysicalHomeomorph_base (j : Jt)
    (z : ClosedArcTubeDomain (F.St j).calibrated.base.radius) :
    (markedTopPhysicalHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inr ⟨Sum.inr j,(z,(0:I))⟩),by rfl⟩).val =
      (F.St j).calibrated.base.map z := by
  change R.top_retraction ((F.St j).calibrated.map (z,(0:I))) = _
  rw [(F.St j).calibrated.zero z]
  exact DFunLike.congr_fun R.top_retracts _

omit [Fintype Ib] [Fintype Jt] in
/-- The REAL bottom 4D base meets the old physical tail EXACTLY at its two
full feet. This is the actual base restriction of original geometric gluing. -/
theorem bottom_base_old_iff_two_feet (i : Ib)
    (z : ClosedArcTubeDomain (F.Sb i).calibrated.base.radius) :
    bottom (U:Set P) ((F.Sb i).calibrated.base.map z) ∈ Aold R m ↔
      (z.1:ℝ)=0 ∨ (z.1:ℝ)=1 := by
  rw [← (F.Sb i).calibrated.zero z]
  exact (F.Sb i).retained (z,(0:I))

omit [Fintype Ib] [Fintype Jt] in
/-- Actual U-valued top base two-foot restriction, with identical real labels. -/
theorem top_base_old_iff_two_feet (j : Jt)
    (z : ClosedArcTubeDomain (F.St j).calibrated.base.radius) :
    top (U:Set P) ((F.St j).calibrated.base.map z) ∈ Aold R m ↔
      (z.1:ℝ)=0 ∨ (z.1:ℝ)=1 := by
  rw [← (F.St j).calibrated.zero z]
  exact (F.St j).retained (z,(0:I))

end Poincare4D.ActualRelativeHalfhandlePairQuotient
