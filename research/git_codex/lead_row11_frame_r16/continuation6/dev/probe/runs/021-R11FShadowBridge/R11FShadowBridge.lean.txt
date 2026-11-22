import R11FAnnularOpenPatch
import R11FFramedCanonicalR3

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower ReferenceWhitneyIsotopy

/-- Coordinates in which the inner and perimeter charts read the same
reference disk, with the two actual normal coordinates unchanged. -/
structure MarkedReferenceCoordinates (r n : ℝ) where
  param : OpenPartialHomeomorph (ℂ × ℂ) Standard
  η : ℝ
  positive : 0 < η
  domain : disk (2*r) ×ˢ disk n ⊆ param.source
  in_room : MapsTo param (disk (2*r) ×ˢ disk n) (whitneyDom 4 η)
  normal : ∀ z w : ℂ, (z,w) ∈ disk (2*r) ×ˢ disk n →
    coordN (param (z,w)) 2 = w.re ∧ coordN (param (z,w)) 3 = w.im
  disk_read : (fun z : ℂ => param (z,0)) '' disk (2*r) = referenceDisk

variable {S : Type} [TopologicalSpace S] {r n : ℝ}
  {ret : C(disk r × disk n,S)} {g : C(disk (2*r),S)} {D A : Set S} {p q : S}

/-- Reads on a single open patch. They require the exact compact product
whenever the patch overlaps it, including on the seam normal fibers. -/
structure MarkedPatchReads (V : MarkedReferenceCoordinates r n)
    (ret : C(disk r × disk n,S)) (g : C(disk (2*r),S)) (D A : Set S) (p q : S)
    (e : OpenPartialHomeomorph Standard S) : Prop where
  d_read : ∀ x ∈ e.source, e x ∈ D ↔ x ∈ modelD
  a_read : ∀ x ∈ e.source, e x ∈ A ↔ x ∈ modelA
  first : whitneyPt 4 (-1) ∈ e.source → e (whitneyPt 4 (-1)) = p
  second : whitneyPt 4 1 ∈ e.source → e (whitneyPt 4 1) = q
  return_read : ∀ z : disk r × disk n, V.param (z.1.val,z.2.val) ∈ e.source →
    e (V.param (z.1.val,z.2.val)) = ret z
  center_read : ∀ z : disk (2*r), V.param (z.val,0) ∈ e.source →
    e (V.param (z.val,0)) = g z

structure MarkedOpenEnds (r n : ℝ) (ret : C(disk r × disk n,S))
    (g : C(disk (2*r),S)) (D A : Set S) (p q : S) where
  reference : MarkedReferenceCoordinates r n
  charts : CompatibleCharts Standard S
  reads : ∀ i, MarkedPatchReads reference ret g D A p q (charts.patch i)

def referenceShadowPatch (V : MarkedReferenceCoordinates r n)
    (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge) : OpenPartialHomeomorph Standard S :=
  V.param.symm.trans (K.calibratedOpenPatch hr E)

/-- The missing bridge is a full normal product of the measured shadow
in the marked coordinates, with compatibility on the open overlap with the
existing end charts. The middle chart is computed from the tube and phase. -/
structure MarkedShadowLink (U : MarkedOpenEnds r n ret g D A p q)
    (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge) : Prop where
  full_tube : FullAnnularTube K
  room : whitneyDom 4 U.reference.η ⊆
    (referenceShadowPatch U.reference K hr E).source ∪ ⋃ i, (U.charts.patch i).source
  reads : MarkedPatchReads U.reference ret g D A p q (referenceShadowPatch U.reference K hr E)
  forward : ∀ i x, x ∈ (referenceShadowPatch U.reference K hr E).source →
    x ∈ (U.charts.patch i).source → referenceShadowPatch U.reference K hr E x = U.charts.patch i x
  backward : ∀ i y, y ∈ (referenceShadowPatch U.reference K hr E).target →
    y ∈ (U.charts.patch i).target →
      (referenceShadowPatch U.reference K hr E).symm y = (U.charts.patch i).symm y

namespace MarkedShadowLink

variable {U : MarkedOpenEnds r n ret g D A p q} {K : RelativePhaseRead r n ret g D A}
  {hr : 0 < r} {E : AnnularCalibration hr K.seamGauge K.outerGauge}
  (H : MarkedShadowLink U K hr E)

private def charts : CompatibleCharts Standard S where
  patch := fun i => i.casesOn (referenceShadowPatch U.reference K hr E) U.charts.patch
  agree := by
    intro i j x hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact H.forward j x hi hj
    | succ i =>
      cases j with
      | zero => exact (H.forward i x hj hi).symm
      | succ j => exact U.charts.agree i j x hi hj
  inverse_agree := by
    intro i j y hi hj
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact H.backward j y hi hj
    | succ i =>
      cases j with
      | zero => exact (H.backward i y hj hi).symm
      | succ j => exact U.charts.inverse_agree i j y hi hj

private theorem readsAt (i : ℕ) :
    MarkedPatchReads U.reference ret g D A p q (H.charts.patch i) := by
  cases i with
  | zero => exact H.reads
  | succ i => exact U.reads i

def atlas : RelativeProductAtlas r n ret g D A p q where
  localCharts := H.charts
  η := U.reference.η
  positive := U.reference.positive
  param := U.reference.param
  domain := U.reference.domain
  in_room := U.reference.in_room
  normal := U.reference.normal
  disk_read := U.reference.disk_read
  room := by
    intro x hx
    rcases H.room hx with h | h
    · exact mem_iUnion.mpr ⟨0,h⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i+1,hi⟩
  d_read i := (H.readsAt i).d_read
  a_read i := (H.readsAt i).a_read
  first i := (H.readsAt i).first
  second i := (H.readsAt i).second
  return_read i := (H.readsAt i).return_read
  center_read i := (H.readsAt i).center_read

theorem calibrated : ChartReadsCalibration K hr E H.atlas := by
  apply (chartReadsCalibration_iff_exact_product K hr H.full_tube E H.atlas).mpr
  intro z w
  let P := U.reference.param
  have hP : (z.val,w.val) ∈ P.source :=
    U.reference.domain ⟨(annulusInDisk z).property,w.property⟩
  obtain ⟨hd,he⟩ := K.calibratedOpenPatch_exact hr E H.full_tube z w
  have hmid : P (z.val,w.val) ∈ (H.charts.patch 0).source := by
    change P (z.val,w.val) ∈ (P.symm.trans (K.calibratedOpenPatch hr E)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨P.map_source hP,?_⟩
    change P.symm (P (z.val,w.val)) ∈ (K.calibratedOpenPatch hr E).source
    rwa [P.left_inv hP]
  change H.charts.paste (P (z.val,w.val)) = _
  rw [H.charts.paste_eq 0 hmid]
  change K.calibratedOpenPatch hr E (P.symm (P (z.val,w.val))) = _
  rwa [P.left_inv hP]

end MarkedShadowLink

theorem calibratedAtlasInput_of_shadowLink (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (U : MarkedOpenEnds r n ret g D A p q)
    (link : Nonempty (AnnularCalibration hr K.seamGauge K.outerGauge) →
      ∃ E : AnnularCalibration hr K.seamGauge K.outerGauge, MarkedShadowLink U K hr E) :
    CalibratedAtlasInput K hr p q := by
  intro h
  obtain ⟨E,J⟩ := link h
  exact ⟨E,J.atlas,J.calibrated⟩

section Actual

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (M : H4BoundaryPhaseReads C.h3 C.h4)
  (i : ℕ) (j : C.BIndex i)

abbrev CanonicalBOpenEnds :=
  MarkedOpenEnds _ _ (C.bReturn i j).returned.chart (canonicalBGlue C i j).glue
    (range (C.bD i j)) (range (C.bA i j)) (C.bFirst i j) (C.bSecond i j)

def CanonicalBShadowLink (ends : CanonicalBOpenEnds C i j) : Prop :=
  let K := M.b i j
  let hr := FiniteKinkPorts.outerRadius_pos _
  Nonempty (AnnularCalibration hr K.seamGauge K.outerGauge) →
    ∃ E : AnnularCalibration hr K.seamGauge K.outerGauge, MarkedShadowLink ends K hr E

theorem canonicalB_calibratedAtlas_of_shadowLink (ends : CanonicalBOpenEnds C i j)
    (link : CanonicalBShadowLink C M i j ends) :
    CalibratedAtlasInput (M.b i j) (FiniteKinkPorts.outerRadius_pos _)
      (C.bFirst i j) (C.bSecond i j) :=
  calibratedAtlasInput_of_shadowLink (M.b i j) _ ends link

end Actual

end Poincare4D.R11F
