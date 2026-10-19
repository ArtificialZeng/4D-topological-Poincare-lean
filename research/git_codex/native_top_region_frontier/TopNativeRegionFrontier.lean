import NativePhysicalEndCharts
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeTopRegionFrontier
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract
open ActualEndRoundingPatch EndLocalRounding EndRoundingSameCut ActualBoundedEndPair

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U : Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

/-- The original top chart followed by the EXISTING open inclusion U→P.
Its required nonempty cap is witnessed by the original critical point p. -/
def ambientTopChart (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :
    OpenPartialHomeomorph (MorseModel 4) P :=
  (F.top.D p.val).χ.trans (U.openPartialHomeomorphSubtypeCoe ⟨p.val.val⟩)

theorem ambientTopChart_apply (p : TopAt (f₁ := f₁) (u := u) (v := v) c)
    (y : MorseModel 4) : ambientTopChart (F:=F) p y = ((F.top.D p.val).χ y).val := rfl

theorem ambientTopChart_source (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :
    (ambientTopChart (F:=F) p).source = (F.top.D p.val).χ.source := by
  simp only [ambientTopChart,OpenPartialHomeomorph.trans_source,
    Opens.openPartialHomeomorphSubtypeCoe_source,preimage_univ,inter_univ]

/-- Elementary continuity proof identical to the existing source
DifferentialGeometry.Topology.continuous_morseNorm; its broader Strip object
bank is not imported. This private helper is not counted as a new result. -/
private theorem continuous_model_norm : Continuous (fun y : MorseModel 4 => morseNorm 4 y) := by
  dsimp [morseNorm]
  exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
    (β := fun _ : Fin 4 => ℝ))

/-- Actual full-W neighborhood, expressed in the original top chart and
original inward height one minus physical height. No closed-region open-map
assertion occurs here. -/
def openTopNeighborhood (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :
    Set (CappedCylinder (U : Set P)) :=
  {w | w.val.1 ∈ (ambientTopChart (F:=F) p).target ∧
    morseNorm 4 ((ambientTopChart (F:=F) p).symm w.val.1)^2 + 2*(1-(w.val.2:ℝ)) <
      (A.qT p).R₂^2}

theorem isOpen_openTopNeighborhood (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :
    IsOpen (openTopNeighborhood A p) := by
  let e := ambientTopChart (F:=F) p
  let base : CappedCylinder (U : Set P) → P := fun w => w.val.1
  let hgt : CappedCylinder (U : Set P) → ℝ := fun w => 1-(w.val.2:ℝ)
  have hbase : Continuous base := continuous_fst.comp continuous_subtype_val
  have hhgt : Continuous hgt := continuous_const.sub
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hs : IsOpen (base ⁻¹' e.target) := e.open_target.preimage hbase
  have hinv : ContinuousOn (fun w => e.symm (base w)) (base ⁻¹' e.target) :=
    e.symm.continuousOn.comp hbase.continuousOn (fun _ hw => hw)
  have hG : ContinuousOn
      (fun w : CappedCylinder (U : Set P) => morseNorm 4 (e.symm (base w))^2+2*hgt w)
      (base ⁻¹' e.target) :=
    ((continuous_model_norm.comp_continuousOn hinv).pow 2).add (hhgt.continuousOn.const_mul 2)
  have hopen := hG.isOpen_inter_preimage (t := Iio ((A.qT p).R₂^2)) hs isOpen_Iio
  simpa [openTopNeighborhood,base,hgt,e,preimage,mem_Iio,inter_def] using hopen

/-- The ORIGINAL top-region point lies in this actual W-open neighborhood
whenever its original model energy is strictly below the original radius. -/
theorem nativeTopPoint_mem_openTopNeighborhood
    (p : TopAt (f₁ := f₁) (u := u) (v := v) c)
    (z : endRegion 4 (A.qT p).R₂)
    (hz : morseNorm 4 z.val.1^2+2*z.val.2 < (A.qT p).R₂^2) :
    nativeTopPoint A p z ∈ openTopNeighborhood A p := by
  let e := ambientTopChart (F:=F) p
  have hsrc : z.val.1 ∈ e.source := by
    rw [ambientTopChart_source]
    exact topRegion_source A p z
  refine ⟨e.map_source hsrc,?_⟩
  change morseNorm 4 (e.symm (e z.val.1))^2+2*(1-(1-z.val.2)) < (A.qT p).R₂^2
  rw [e.left_inv hsrc]
  nlinarith [hz]

/-- Reconstruct an original top model point from ANY point of the full-W
neighborhood, using actual inward height. This proves neighborhood inclusion
in the original image, rather than presuming the image is open. -/
theorem openTopNeighborhood_subset_range
    (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :
    openTopNeighborhood A p ⊆ range (nativeTopPoint A p) := by
  let e := ambientTopChart (F:=F) p
  rintro w ⟨hw1,hw2⟩
  let y := e.symm w.val.1
  have hright : e y = w.val.1 := e.right_inv hw1
  have ht0 : 0 ≤ 1-(w.val.2:ℝ) := sub_nonneg.mpr w.val.2.property.2
  let z' : endRegion 4 (A.qT p).R₂ :=
    ⟨(y,1-(w.val.2:ℝ)),ht0,le_of_lt hw2⟩
  refine ⟨z',?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hright
  · apply Subtype.ext
    change 1-(1-(w.val.2:ℝ)) = (w.val.2:ℝ)
    ring

/-- Strict original top energy gives membership in the W-interior of the
range of the SAME nativeTopPoint on the original closed region. -/
theorem nativeTopPoint_mem_interior_range
    (p : TopAt (f₁ := f₁) (u := u) (v := v) c)
    (z : endRegion 4 (A.qT p).R₂)
    (hz : morseNorm 4 z.val.1^2+2*z.val.2 < (A.qT p).R₂^2) :
    nativeTopPoint A p z ∈ interior (range (nativeTopPoint A p)) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_openTopNeighborhood A p).mem_nhds
      (nativeTopPoint_mem_openTopNeighborhood A p z hz))
    (openTopNeighborhood_subset_range A p))

end Poincare4D.NativeTopRegionFrontier

#print axioms Poincare4D.NativeTopRegionFrontier.nativeTopPoint_mem_interior_range
