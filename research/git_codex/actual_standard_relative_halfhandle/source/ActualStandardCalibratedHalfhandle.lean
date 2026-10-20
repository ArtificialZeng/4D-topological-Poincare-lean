import ActualStandardRelativeHalfhandle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualStandardRelativeHalfhandle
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


/-- Original axial labels are also preserved by the TRUE inverse. -/
theorem standard_inverse_axis {r : ℝ} (hr : 0<r) (y : StandardRelativeHalfhandle) :
    ((actualStandardHomeomorph hr).symm y).1.1 = y.1 := by
  have h := actualStandardHomeomorph_axis hr ((actualStandardHomeomorph hr).symm y)
  rw [(actualStandardHomeomorph hr).apply_symm_apply] at h
  exact h.symm

/-- The inverse maps the full standard flat disk precisely to the original
physical zero-clock face. -/
theorem standard_inverse_physical_iff {r : ℝ} (hr : 0<r) (y : StandardRelativeHalfhandle) :
    (((actualStandardHomeomorph hr).symm y).2:ℝ)=0 ↔ y.2.val 0=0 := by
  have h := actualStandardHomeomorph_physical_iff hr ((actualStandardHomeomorph hr).symm y)
  rw [(actualStandardHomeomorph hr).apply_symm_apply] at h
  exact h.symm

/-- SAME actual bottom G, merely expressed in the genuine standard TOP
half-ball source by the explicit inverse normalization. -/
def bottomStandardMap (i : Ib) : StandardRelativeHalfhandle → CappedCylinder (U:Set P) :=
  (F.Sb i).calibrated.map ∘ (actualStandardHomeomorph (F.Sb i).calibrated.base.radius_pos).symm

/-- SAME actual top G; original inward clock zero is literal physical top. -/
def topStandardMap (j : Jt) : StandardRelativeHalfhandle → CappedCylinder (U:Set P) :=
  (F.St j).calibrated.map ∘ (actualStandardHomeomorph (F.St j).calibrated.base.radius_pos).symm

theorem bottomStandardMap_closedEmbedding (i : Ib) : IsClosedEmbedding (bottomStandardMap F i) :=
  (F.Sb i).calibrated.closed_embedding.comp
    (actualStandardHomeomorph (F.Sb i).calibrated.base.radius_pos).symm.isClosedEmbedding

theorem topStandardMap_closedEmbedding (j : Jt) : IsClosedEmbedding (topStandardMap F j) :=
  (F.St j).calibrated.closed_embedding.comp
    (actualStandardHomeomorph (F.St j).calibrated.base.radius_pos).symm.isClosedEmbedding

/-- Every original whole source point has EXACTLY its old actual G value. -/
theorem bottomStandardMap_actual (i : Ib)
    (z : WholeHalfHandleDomain (F.Sb i).calibrated.base.radius) :
    bottomStandardMap F i (actualStandardHomeomorph (F.Sb i).calibrated.base.radius_pos z) =
      (F.Sb i).calibrated.map z := by
  simp [bottomStandardMap,Function.comp_def]

theorem topStandardMap_actual (j : Jt)
    (z : WholeHalfHandleDomain (F.St j).calibrated.base.radius) :
    topStandardMap F j (actualStandardHomeomorph (F.St j).calibrated.base.radius_pos z) =
      (F.St j).calibrated.map z := by
  simp [topStandardMap,Function.comp_def]

/-- The whole old-tail intersection is EXACTLY the TWO full standard feet,
proved internally from the retained supplier for SAME actual halfhandle. -/
theorem bottomStandardMap_retained_iff (i : Ib) (y : StandardRelativeHalfhandle) :
    bottomStandardMap F i y ∈ retainedSet R m ↔ y.1.val=0 ∨ y.1.val=1 := by
  change (F.Sb i).calibrated.map _ ∈ retainedSet R m ↔ _
  rw [(F.Sb i).retained,standard_inverse_axis]

theorem topStandardMap_retained_iff (j : Jt) (y : StandardRelativeHalfhandle) :
    topStandardMap F j y ∈ retainedSet R m ↔ y.1.val=0 ∨ y.1.val=1 := by
  change (F.St j).calibrated.map _ ∈ retainedSet R m ↔ _
  rw [(F.St j).retained,standard_inverse_axis]

/-- Literal bottom physical range iff the ENTIRE standard equatorial disk;
this does not assert time preservation on any unproved native open germ. -/
theorem bottomStandardMap_physical_iff (i : Ib) (y : StandardRelativeHalfhandle) :
    bottomStandardMap F i y ∈ range (bottom (U:Set P)) ↔ y.2.val 0=0 := by
  change (F.Sb i).calibrated.map _ ∈ range (bottom (U:Set P)) ↔ _
  rw [(F.Sb i).calibrated.mem_bottom_iff,standard_inverse_physical_iff]

theorem topStandardMap_physical_iff (j : Jt) (y : StandardRelativeHalfhandle) :
    topStandardMap F j y ∈ range (top (U:Set P)) ↔ y.2.val 0=0 := by
  change (F.St j).calibrated.map _ ∈ range (top (U:Set P)) ↔ _
  rw [(F.St j).calibrated.mem_top_iff,standard_inverse_physical_iff]

/-- Exact original base labels, including full foot disks and their edges. -/
theorem bottomStandardMap_base (i : Ib)
    (z : ClosedArcTubeDomain (F.Sb i).calibrated.base.radius) :
    bottomStandardMap F i
      (actualBaseToStandardPhysical (F.Sb i).calibrated.base.radius_pos z).val =
      bottom (U:Set P) ((F.Sb i).calibrated.base.map z) := by
  change bottomStandardMap F i
    (actualStandardHomeomorph (F.Sb i).calibrated.base.radius_pos (z,(0:I))) = _
  rw [bottomStandardMap_actual,(F.Sb i).calibrated.zero]

theorem topStandardMap_base (j : Jt)
    (z : ClosedArcTubeDomain (F.St j).calibrated.base.radius) :
    topStandardMap F j
      (actualBaseToStandardPhysical (F.St j).calibrated.base.radius_pos z).val =
      top (U:Set P) ((F.St j).calibrated.base.map z) := by
  change topStandardMap F j
    (actualStandardHomeomorph (F.St j).calibrated.base.radius_pos (z,(0:I))) = _
  rw [topStandardMap_actual,(F.St j).calibrated.zero]

end Poincare4D.ActualStandardRelativeHalfhandle
