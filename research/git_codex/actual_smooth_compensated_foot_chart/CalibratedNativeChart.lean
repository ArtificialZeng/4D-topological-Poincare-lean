import NativeArcNormalLift
import ActualNativeSmoothEndCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.CalibratedNativeChart
open ManifoldArcRealization NativeArcNormalLift NormalPreservingNativeLift
  NativeSmoothEndCollar CollaredNeatTubeProducer RegularEmbeddedArcTube
  SourceSafeRetainedHalfspaceChart ActualHeightCompensatedFoot
  OriginalCountableMorseDecomposition ProperCobordism RelativeNormalHeightCalibration

variable {M W : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [TopologicalSpace W] [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) W]

def physicalProduct
    (A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞) :
    PartialDiffeomorph arcEndModel endModel ArcEndParameters (M×unitInterval) ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.prod A
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).toPartialDiffeomorph

def rawChart
    (A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞)
    (N : PartialDiffeomorph endModel endModel (M×unitInterval) W ∞)
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) :
    PartialDiffeomorph arcEndModel endModel ArcEndParameters W ∞ :=
  ((arcNormalLift P hP w hw).trans (physicalProduct A)).trans N

theorem rawChart_apply
    (A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞)
    (N : PartialDiffeomorph endModel endModel (M×unitInterval) W ∞)
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (z : ArcEndParameters) :
    rawChart A N P hP w hw z=N (A ((P (z.1.1,w*(z.2:ℝ))).1,z.1.2),z.2) := rfl

/-- The genuine open germ region is defined using the partial chart's actual
continuous source. No global continuity of the arbitrarily completed inverse
is inferred. -/
def germRegion
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (c d η : ℝ) :
    Set ArcEndParameters :=
  ((arcNormalLift P hP w hw).source ∩ (arcNormalLift P hP w hw) ⁻¹'
    {z | |z.1.1-c|<d ∧ ‖z.1.2‖<d}) ∩ {z | |z.1.1-c|<η}

theorem germRegion_open
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (c d η : ℝ) :
    IsOpen (germRegion P hP w hw c d η) := by
  have hbox : IsOpen {z : ArcEndParameters | |z.1.1-c|<d ∧ ‖z.1.2‖<d} := by
    change IsOpen ({z : ArcEndParameters | |z.1.1-c|<d} ∩ {z | ‖z.1.2‖<d})
    have ht : Continuous (fun z : ArcEndParameters => |z.1.1-c|) := by fun_prop
    have hv : Continuous (fun z : ArcEndParameters => ‖z.1.2‖) := by fun_prop
    exact (isOpen_lt ht continuous_const).inter (isOpen_lt hv continuous_const)
  exact ((arcNormalLift P hP w hw).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
    (arcNormalLift P hP w hw).open_source hbox).inter
      (isOpen_lt (by fun_prop) continuous_const)

def calibratedChart
    (A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞)
    (N : PartialDiffeomorph endModel endModel (M×unitInterval) W ∞)
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (c d η : ℝ) :
    PartialDiffeomorph arcEndModel endModel ArcEndParameters W ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    (rawChart A N P hP w hw) (germRegion P hP w hw c d η)
    (germRegion_open P hP w hw c d η)

theorem calibratedChart_apply
    (A : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞)
    (N : PartialDiffeomorph endModel endModel (M×unitInterval) W ∞)
    (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)
    (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (hw : 0<w) (c d η : ℝ)
    (z : ArcEndParameters) :
    calibratedChart A N P hP w hw c d η z=
      N (A ((P (z.1.1,w*(z.2:ℝ))).1,z.1.2),z.2) := rfl

variable {P₀ : Type} [TopologicalSpace P₀] [ChartedSpace Euclidean4 P₀]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P₀] [T2Space P₀]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A real native-smooth chart is produced around the ENTIRE closed physical
foot. The old four-dimensional chart is fixed on the zero-normal boundary.
Its original Morse height is calibrated on the WHOLE actual open source. -/
theorem exists_original_bottom_calibrated_native_chart
    {U : Opens P₀} (R : OriginalRealization U)
    {D : Set P₀} {p q : P₀} {T : RegularArcTube D p q} {a : ℝ}
    (C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P₀) x∈RetainedClosedComponents.retained {y | a≤R.function y}})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P₀)))
    (c : ℝ) (hc : c=0 ∨ c=1)
    (hd : deriv (fun t => R.bottom_function (T.center t)) c ≠ 0) :
    ∃ r : ℝ, 0<r ∧ r≤C.neat.radius ∧
      ∃ w : ℝ, 0<w ∧ w<1 ∧ ∃ G : PartialDiffeomorph arcEndModel endModel ArcEndParameters
          (CappedCylinder (U:Set P₀)) ∞,
        (∀v : Metric.closedBall (0:Fin 3→ℝ) r,
          ((c,(v:Fin 3→ℝ)),(0:unitInterval))∈G.source) ∧
        (∀z∈G.source,R.function (G z)=R.bottom_function (T.center z.1.1)) ∧
        (∀z∈G.source,z.2=0 → G z=bottom (U:Set P₀) (H.chart z.1)) ∧
        (∀z, ((G z).val.2:ℝ)=w*(z.2:ℝ)) := by
  obtain ⟨B⟩ := exists_whole_foot_base C H c hc
  obtain ⟨N⟩ := exists_original_bottom_native_smooth_collar R B.base B.closed_embedding.continuous
  have hh : ContDiff ℝ ∞ (fun t => R.bottom_function (T.center t)) :=
    (R.data.bottom_smooth.comp T.smooth).contDiff
  obtain ⟨P,hcP,hread,η,hη,hrect,haxis⟩ :=
    exists_relative_normal_height_calibration hh c hd
  have hn : ∀z∈P.source,(P z).2=z.2 := fun z hz => (hread z hz).1
  let w : ℝ := 2*N.collar.width
  have hw : 0<w := mul_pos (by norm_num) N.collar.width_pos
  let G := calibratedChart H.chart N.chart P hn w hw c C.width η
  have hPc : P (c,0)=(c,0) := haxis c (by simpa using hη)
  refine ⟨B.radius,B.radius_pos,B.radius_le,w,hw,(by dsimp [w]; linarith [N.width_lt_half]),G,?_,?_,?_,?_⟩
  · intro v
    let b : BaseFootBox c B.width B.radius :=
      (⟨c,⟨by linarith [B.width_pos],by linarith [B.width_pos]⟩⟩,v)
    have hb : H.chart (c,(v:Fin 3→ℝ))=B.base b := (B.formula b).symm
    have hzN := N.whole_source (b,0)
    rw [halfClock_zero] at hzN
    have hL : arcNormalLift P hn w hw ((c,(v:Fin 3→ℝ)),0)=((c,(v:Fin 3→ℝ)),0) := by
      rw [arcNormalLift_apply]
      simp only [show ((0:unitInterval):ℝ)=0 from rfl,mul_zero,hPc]
    change (((((c,(v:Fin 3→ℝ)),(0:unitInterval))∈(arcNormalLift P hn w hw).source ∧
      arcNormalLift P hn w hw ((c,(v:Fin 3→ℝ)),0)∈(physicalProduct H.chart).source) ∧
      physicalProduct H.chart (arcNormalLift P hn w hw ((c,(v:Fin 3→ℝ)),0))∈N.chart.source) ∧ _)
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · exact (arcNormalLift_source P hn w hw _).2 (by simpa using hcP)
    · rw [hL]
      exact ⟨B.source b,mem_univ _⟩
    · rw [hL]
      change (H.chart (c,(v:Fin 3→ℝ)),(0:unitInterval))∈N.chart.source
      simpa only [hb] using hzN
    · change (((c,(v:Fin 3→ℝ)),(0:unitInterval))∈(arcNormalLift P hn w hw).source ∧ _)
        ∧ |c-c|<η
      refine ⟨⟨(arcNormalLift_source P hn w hw _).2 (by simpa using hcP),?_⟩,by simpa using hη⟩
      change |(arcNormalLift P hn w hw ((c,(v:Fin 3→ℝ)),0)).1.1-c|<C.width ∧
        ‖(arcNormalLift P hn w hw ((c,(v:Fin 3→ℝ)),0)).1.2‖<C.width
      rw [hL]
      refine ⟨by simpa using C.width_pos,?_⟩
      have hv : ‖(v:Fin 3→ℝ)‖≤B.radius := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
      exact hv.trans_lt B.radius_lt_width
  · intro z hz
    have hraw : z∈(rawChart H.chart N.chart P hn w hw).source := hz.1
    have hL : z∈(arcNormalLift P hn w hw).source := hraw.1.1
    have hN : (H.chart ((P (z.1.1,w*(z.2:ℝ))).1,z.1.2),z.2)∈N.chart.source := hraw.2
    have hbox : |(P (z.1.1,w*(z.2:ℝ))).1-c|<C.width ∧ ‖z.1.2‖<C.width := hz.2.1.2
    rw [calibratedChart_apply,N.height_on_source _ hN,H.formula]
    have hr := C.readout (P (z.1.1,w*(z.2:ℝ))).1 z.1.2 hbox.2.le
    have he : R.bottom_function (T.chart (C.neat.correction
        ((P (z.1.1,w*(z.2:ℝ))).1,z.1.2)))=
        R.bottom_function (T.center (P (z.1.1,w*(z.2:ℝ))).1) := by
      rcases hc with rfl|rfl
      · exact (hr.1 (by simpa using hbox.1)).2
      · exact (hr.2 hbox.1).2
    rw [he]
    have hps := (arcNormalLift_source P hn w hw z).1 hL
    simpa only [w, (hread _ hps).1] using (hread _ hps).2
  · intro z hz hz0
    have ht : |z.1.1-c|<η := hz.2.2
    have hp := haxis z.1.1 ht
    have hcoords := N.native_coordinates (H.chart z.1,0)
    apply Subtype.ext
    apply Prod.ext
    · change (G z).val.1=H.chart z.1
      rw [calibratedChart_apply,hz0]
      simpa only [show ((0:unitInterval):ℝ)=0 from rfl,mul_zero,hp] using hcoords.1
    · apply Subtype.ext
      change ((G z).val.2:ℝ)=0
      rw [calibratedChart_apply,hz0]
      simpa only [show ((0:unitInterval):ℝ)=0 from rfl,mul_zero,hp] using hcoords.2

  · intro z
    rw [calibratedChart_apply]
    exact (N.native_coordinates _).2

end Poincare4D.CalibratedNativeChart
