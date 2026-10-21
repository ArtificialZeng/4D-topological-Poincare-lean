import NativeHiFaceSmallProductMiddleTarget

/-! Exact small-product hi-face consumer of NativeReachBottomLeaves. No proof is asserted here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddle
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance



/-- Literal native small-product hi₁ face belongs to the actual closed middle.
All sign/tube data are supplied by already proved DS202 and LEAD004 geometry. -/
theorem nativeHiFaceSmallProductMiddle_holds [T2Space P] :
    NativeReachBottomLeaves.nativeHiFaceSmallProductMiddle
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve x hx hface hbound
  obtain ⟨hy,hsq,hχ⟩ := NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hx
  obtain ⟨_,hT⟩ := NativeQPositiveFaceCore.hi₁_face D F hp hq hg hε hchart hlt C K G
    NativeQHiFaceSign.nativeQHiFaceSignTarget_proof hy (by rw [hχ];exact hface)
  rw [hχ] at hT
  have hid := NativeQPositiveFaceCore.qNormProductSq_eq_ζ D F hp hq hg hε hchart hlt C K G hsq
    (by rw [hχ];exact hT)
  rw [hχ] at hid
  have hζ : ‖k.middle.ζ x‖≤K.δ' := by
    by_contra hn
    have hlt : K.δ'<‖k.middle.ζ x‖ := not_le.mp hn
    have hs : K.δ'^2<‖k.middle.ζ x‖^2 :=
      (pow_lt_pow_iff_left₀ K.hδ'.le (norm_nonneg _) two_ne_zero).2 hlt
    have hm : 0<(‖k.middle.ζ x‖^2-K.δ'^2)*
        (2*C.data.ν+‖k.middle.ζ x‖^2+K.δ'^2) :=
      mul_pos (sub_pos.mpr hs) (by have := C.data.hν; positivity)
    dsimp only [NativeQPositiveFaceTargets.qNormProductBound] at hbound
    nlinarith only [hid,hbound,hm]
  have hheight : g x∈Icc (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2) := by
    rw [hface]
    change k.middle.c₁-k.middle.η/2≤k.middle.c₂-k.middle.η/4 ∧
      k.middle.c₂-k.middle.η/4≤k.middle.c₂+k.middle.η/2
    have hLH := NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
    change k.middle.c₁+k.middle.η/4<k.middle.c₂-k.middle.η/4 at hLH
    constructor <;> linarith [k.middle.hη]
  have hcarrier : x∈k.middle.carrier :=
    (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
      D F hq k.middle hg x hT).2 ⟨hheight,hζ⟩
  refine ⟨hcarrier,?_,hface.le⟩
  rw [hface]
  exact (NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G).le

end Poincare4D.NativeRelativeCriticalSwap.NativeHiFaceSmallProductMiddle
