import R11FSeamCalibration
import R11FNativeSeam

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (M : H4BoundaryPhaseReads C.h3 C.h4)

def halveBComparisonTubes : H4BoundaryPhaseReads C.h3 C.h4 :=
  { M with b := fun i j => halfNormalRead (M.b i j) }

/-- If the actual B site is calibrated once, changing just the coordinate
scale of its comparison tube produces another admissible boundary read with
the same framing and full annular domain, for which calibration fails. -/
theorem canonicalB_rescale_preserves_framing_blocks_atlas (i : ℕ) (j : C.BIndex i)
    (framing : H4WhitneyFramingLeaf C.h3 C.h4 M) (room : FullAnnularTube (M.b i j))
    (old : CalibratedAtlasInput (M.b i j) (FiniteKinkPorts.outerRadius_pos _)
      (C.bFirst i j) (C.bSecond i j)) :
    let M' := halveBComparisonTubes C M
    H4WhitneyFramingLeaf C.h3 C.h4 M' ∧ FullAnnularTube (M'.b i j) ∧
      ¬ CalibratedAtlasInput (M'.b i j) (FiniteKinkPorts.outerRadius_pos _)
        (C.bFirst i j) (C.bSecond i j) := by
  let K := M.b i j
  let hr := FiniteKinkPorts.outerRadius_pos
    (rootKinks ((C.h3.toR3.T.Bconstructed (i+1)).tree j))
  obtain ⟨E⟩ := AnnularCalibration.nonempty_of_extension hr
    ((K.defect_zero_iff_extensions hr).mp (framing.1 i j))
  refine ⟨⟨?_,framing.2⟩,halfNormalRead_full K room,halfNormalRead_blocks_atlas K hr E old⟩
  intro k l
  exact (halfNormalRead_defect (M.b k l) _).trans (framing.1 k l)

/-- On every supplied actual package, an available full measured B tube
and the framing certificate admit a calibration-failing read at the same site. -/
theorem canonicalB_full_read_and_framing_allow_uncalibrated (i : ℕ) (j : C.BIndex i)
    (framing : H4WhitneyFramingLeaf C.h3 C.h4 M) (room : FullAnnularTube (M.b i j)) :
    ∃ M' : H4BoundaryPhaseReads C.h3 C.h4,
      (M'.b i j).outer = (M.b i j).outer ∧ H4WhitneyFramingLeaf C.h3 C.h4 M' ∧
        FullAnnularTube (M'.b i j) ∧
        ¬ CalibratedAtlasInput (M'.b i j) (FiniteKinkPorts.outerRadius_pos _)
          (C.bFirst i j) (C.bSecond i j) := by
  by_cases old : CalibratedAtlasInput (M.b i j) (FiniteKinkPorts.outerRadius_pos _)
      (C.bFirst i j) (C.bSecond i j)
  · exact ⟨halveBComparisonTubes C M,rfl,
      canonicalB_rescale_preserves_framing_blocks_atlas C M i j framing room old⟩
  · exact ⟨M,rfl,framing,room,old⟩

/-- The necessary opening measurement is on the literal native H4 frame
at all normal points of the seam. It keeps the native angular point. -/
theorem canonicalB_native_seam_required (i : ℕ) (j : C.BIndex i)
    (framing : H4WhitneyFramingLeaf C.h3 C.h4 M)
    (geometry : CalibratedAtlasInput (M.b i j) (FiniteKinkPorts.outerRadius_pos _)
      (C.bFirst i j) (C.bSecond i j))
    (z : GaugeCircle (rootR ((C.h3.toR3.T.Bconstructed (i+1)).tree j)))
    (w : disk (C.h3.toR3.d.base.minusRequest i j).radius) :
    let K := M.b i j
    let y := (C.h3.toR3.d.base.minusRequest i j).targetFrame.frameExtension (z.val,w.val)
    y ∈ K.tube.target ∧ K.tube.symm y = (z.val,(K.seamGauge z : ℂ)*w.val) := by
  let K := M.b i j
  let hr := FiniteKinkPorts.outerRadius_pos
    (rootKinks ((C.h3.toR3.T.Bconstructed (i+1)).tree j))
  let ρ := C.h3.toR3.d.base.minusRequest i j
  have hz : ρ.targetFrame.framed.cut < ‖(innerPoint z).val‖ := by
    change ρ.targetFrame.framed.cut < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact ρ.targetFrame.framed.cut_lt
  have hn := (native_frame_reads_full_return_collar (C.bReturn i j) (innerPoint z,w) hz).2
  obtain ⟨E,T,h⟩ := relativeAtlas_of_defect_zero K hr (framing.1 i j) geometry
  change ρ.targetFrame.frameExtension (z.val,w.val) ∈ K.tube.target ∧
    K.tube.symm (ρ.targetFrame.frameExtension (z.val,w.val)) = (z.val,(K.seamGauge z : ℂ)*w.val)
  change ρ.targetFrame.frameExtension (z.val,w.val) = (C.bReturn i j).returned.chart (innerPoint z,w)
    at hn
  rw [hn]
  exact calibrated_seam_product_exact K hr E T h z w

end Poincare4D.R11F
