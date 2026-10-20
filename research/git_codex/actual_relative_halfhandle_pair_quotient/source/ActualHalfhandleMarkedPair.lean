import ActualHalfhandleSourceMarks
import Mathlib.Topology.Homeomorph.Lemmas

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


/-- Literal physical bottom trace INSIDE the SAME actual enlarged space. -/
def actualBottomTrace : Set (Enlarged F) :=
  {y | y.val ∈ range (bottom (U:Set P))}

/-- Literal U-valued top trace inside SAME actual enlarged space. -/
def actualTopTrace : Set (Enlarged F) :=
  {y | y.val ∈ range (top (U:Set P))}

/-- The exact h-preimage equality is PROVED from independently source-defined
bottom marking, not made the definition of that marking. -/
theorem bottom_trace_preimage :
    (glueHomeomorph F) ⁻¹' actualBottomTrace F = {q | bottomMarkedQuotient F q} := by
  ext q
  exact (bottomMarkedQuotient_iff_actual F q).symm

/-- Simultaneous top identification by SAME h and SAME quotient. -/
theorem top_trace_preimage :
    (glueHomeomorph F) ⁻¹' actualTopTrace F = {q | topMarkedQuotient F q} := by
  ext q
  exact (topMarkedQuotient_iff_actual F q).symm

/-- Genuine marked subtype homeomorphism induced by the SAME original h. -/
def markedBottomHomeomorph :
    {q : Quotient (glueSetoid F) // bottomMarkedQuotient F q} ≃ₜ actualBottomTrace F :=
  (glueHomeomorph F).subtype (bottomMarkedQuotient_iff_actual F)

/-- The OTHER marked subtype is identified by the VERY SAME h, not an
independently chosen whole-space or boundary homeomorphism. -/
def markedTopHomeomorph :
    {q : Quotient (glueSetoid F) // topMarkedQuotient F q} ≃ₜ actualTopTrace F :=
  (glueHomeomorph F).subtype (topMarkedQuotient_iff_actual F)

@[simp] theorem markedBottomHomeomorph_coe
    (q : {q : Quotient (glueSetoid F) // bottomMarkedQuotient F q}) :
    (markedBottomHomeomorph F q).val = (glueHomeomorph F) q.val := rfl

@[simp] theorem markedTopHomeomorph_coe
    (q : {q : Quotient (glueSetoid F) // topMarkedQuotient F q}) :
    (markedTopHomeomorph F q).val = (glueHomeomorph F) q.val := rfl

/-- Exact old-bottom point equation, in literal W, for this marked homeomorphism. -/
theorem markedBottomHomeomorph_old_val (a : Aold R m)
    (ha : a.val ∈ range (bottom (U:Set P))) :
    (markedBottomHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inl a),by exact ha⟩).val.val = a.val := rfl

/-- Exact old-top point equation, same original h. -/
theorem markedTopHomeomorph_old_val (a : Aold R m)
    (ha : a.val ∈ range (top (U:Set P))) :
    (markedTopHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inl a),by exact ha⟩).val.val = a.val := rfl

/-- EVERY marked original whole bottom point has precisely its SAME actual G
value, with its actual original radius and zero inward normal clock. -/
theorem markedBottomHomeomorph_whole_val (i : Ib)
    (z : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius) (hz : (z.2:ℝ)=0) :
    (markedBottomHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inr ⟨Sum.inl i,z⟩),by exact hz⟩).val.val =
      (F.Sb i).calibrated.map z := rfl

/-- EVERY marked original whole top point has precisely SAME actual G value. -/
theorem markedTopHomeomorph_whole_val (j : Jt)
    (z : WholeHalfHandleDomain (F.St j).calibrated.base.radius) (hz : (z.2:ℝ)=0) :
    (markedTopHomeomorph F
      ⟨Quotient.mk (glueSetoid F) (Sum.inr ⟨Sum.inr j,z⟩),by exact hz⟩).val.val =
      (F.St j).calibrated.map z := rfl

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  [Fintype Ib] [Fintype Jt] in
/-- The TWO literal physical ends of actual W are disjoint, by their actual
0/1 clock coordinates. This is not a separate pair-separation hypothesis. -/
theorem physical_end_ranges_disjoint :
    Disjoint (range (bottom (U:Set P))) (range (top (U:Set P))) := by
  apply Set.disjoint_left.mpr
  intro w hwB hwT
  obtain ⟨p,hp⟩ := hwB
  obtain ⟨q,hq⟩ := hwT
  have hclock := congrArg (fun w : CappedCylinder (U:Set P) => (w.val.2:ℝ))
    (hp.trans hq.symm)
  change (0:ℝ)=1 at hclock
  norm_num at hclock

/-- No original total-source point carries BOTH independent geometric marks. -/
theorem source_marks_disjoint :
    Disjoint {x : TotalSpace F | bottomMarkedTotal F x} {x | topMarkedTotal F x} := by
  apply Set.disjoint_left.mpr
  intro x hb ht
  exact Set.disjoint_left.mp (physical_end_ranges_disjoint (U:=U))
    ((bottomMarkedTotal_iff_actual F x).mp hb) ((topMarkedTotal_iff_actual F x).mp ht)

/-- Saturation cannot identify a marked bottom point with a marked top point. -/
theorem no_cross_end_eqvGen {x y : TotalSpace F}
    (hx : bottomMarkedTotal F x) (hy : topMarkedTotal F y) :
    ¬ Relation.EqvGen (glueRel F) x y := by
  intro h
  have hb := (bottomMarkedTotal_eqvGen_iff F h).mp hx
  exact Set.disjoint_left.mp (source_marks_disjoint F) hb hy

/-- Exact cross-end exclusion for the original quotient classes themselves. -/
theorem no_cross_end_quotient_eq {x y : TotalSpace F}
    (hx : bottomMarkedTotal F x) (hy : topMarkedTotal F y) :
    Quotient.mk (glueSetoid F) x ≠ Quotient.mk (glueSetoid F) y := by
  intro h
  exact no_cross_end_eqvGen F hx hy (Quotient.exact h)

/-- Both quotient marked subtypes are disjoint under the SAME h. -/
theorem quotient_marks_disjoint :
    Disjoint {q : Quotient (glueSetoid F) | bottomMarkedQuotient F q}
      {q | topMarkedQuotient F q} := by
  apply Set.disjoint_left.mpr
  intro q hb ht
  exact Set.disjoint_left.mp (physical_end_ranges_disjoint (U:=U))
    ((bottomMarkedQuotient_iff_actual F q).mp hb)
    ((topMarkedQuotient_iff_actual F q).mp ht)

/-- Simultaneous relative-pair conclusion: independently geometric markings
are saturated and SAME original h identifies BOTH literal physical traces.
It does not assert smooth rounding or an index-one handle exchange. -/
theorem same_homeomorph_identifies_both_traces :
    (glueHomeomorph F) ⁻¹' actualBottomTrace F = {q | bottomMarkedQuotient F q} ∧
    (glueHomeomorph F) ⁻¹' actualTopTrace F = {q | topMarkedQuotient F q} ∧
    Disjoint {q : Quotient (glueSetoid F) | bottomMarkedQuotient F q}
      {q | topMarkedQuotient F q} :=
  ⟨bottom_trace_preimage F,top_trace_preimage F,quotient_marks_disjoint F⟩

end Poincare4D.ActualRelativeHalfhandlePairQuotient
