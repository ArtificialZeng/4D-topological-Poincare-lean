import B2CProductStripReadR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B)

theorem axis_continuousR3b : Continuous axis := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [axis,ite_true]
    change Continuous (id : ℝ → ℝ)
    exact continuous_id
  · simpa [axis,hi] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))

def gamma (t : ℝ) : ProductNativeR3b := C.flow.flow t (B.e (axis 0))

theorem gamma_continuous : Continuous C.gamma :=
  (C.flow.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous

theorem gamma_orbit (s t : ℝ) : C.gamma (s+t) = C.flow.flow s (C.gamma t) := by
  unfold gamma
  rw [C.flow.add,add_comm]

theorem gamma_avoids_centers (t : ℝ) : C.gamma t ≠ B.p ∧ C.gamma t ≠ B.q := by
  have hz : axis 0 ∈ B.e.source := B.box_source (B.openBox_sub
    (B.center_in ⟨by linarith [B.r_pos],B.r_pos.le⟩))
  have hnp : B.e (axis 0) ≠ B.p := by
    intro he
    have hh := B.e.toOpenPartialHomeomorph.injOn hz
      (B.box_source (B.openBox_sub (B.center_in ⟨by linarith [B.r_pos],le_rfl⟩))) he
    have hc := congrFun hh (0 : Fin 5)
    have : (0:ℝ) = B.r := by simpa [axis] using hc
    linarith [B.r_pos]
  have hnq : B.e (axis 0) ≠ B.q := by
    intro he
    have hh := B.e.toOpenPartialHomeomorph.injOn hz
      (B.box_source (B.openBox_sub (B.center_in ⟨le_rfl,by linarith [B.r_pos]⟩))) he
    have hc := congrFun hh (0 : Fin 5)
    have : (0:ℝ) = -B.r := by simpa [axis] using hc
    linarith [B.r_pos]
  exact ⟨fun h => hnp (C.flow.flow_injective t (h.trans (C.flow.flow_crit
    (show B.p ∈ B.critPair from (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mpr (Or.inl rfl)) t).symm)),
    fun h => hnq (C.flow.flow_injective t (h.trans (C.flow.flow_crit
    (show B.q ∈ B.critPair from (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mpr (Or.inr rfl)) t).symm))⟩

def axialSegment : Set ProductNativeR3b := B.e '' (axis '' Icc (-B.r) B.r)

theorem axialSegment_compact : IsCompact (axialSegment (B := B)) := by
  have hi : axis '' Icc (-B.r) B.r ⊆ B.box := by
    rintro _ ⟨s,hs,rfl⟩
    exact B.openBox_sub (B.center_in hs)
  exact (isCompact_Icc.image axis_continuousR3b).image_of_continuousOn
    (B.e.contMDiffOn.continuousOn.mono (hi.trans B.box_source))

/-- The complete native trajectory through the middle of the cubic
stays on the actual axis segment. Coordinate uniqueness gives local
invariance and compactness gives global continuation. -/
theorem gamma_stays_axis (t : ℝ) : C.gamma t ∈ axialSegment (B := B) := by
  let K := C.gamma ⁻¹' axialSegment (B := B)
  have hKc : IsClosed K := axialSegment_compact.isClosed.preimage C.gamma_continuous
  let O := B.openBox ∩ (fun y : E5 => y 0) ⁻¹' Ioo (-B.r) B.r
  have hO : IsOpen O := B.openBox_open.inter (isOpen_Ioo.preimage (continuous_apply 0))
  have hEO := B.e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO
    (fun _ hx => B.box_source (B.openBox_sub hx.1))
  have hKo : IsOpen K := by
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨_,⟨a,ha,rfl⟩,hsa⟩ := (show C.gamma s ∈ axialSegment (B := B) from hs)
    have ha' : a ∈ Ioo (-B.r) B.r := by
      refine ⟨lt_of_le_of_ne ha.1 (fun h => (C.gamma_avoids_centers s).2 ?_),
        lt_of_le_of_ne ha.2 (fun h => (C.gamma_avoids_centers s).1 ?_)⟩
      · simpa [B2CProductBornStateR3b.q,h] using hsa.symm
      · simpa [B2CProductBornStateR3b.p,h] using hsa.symm
    have hOs : C.gamma s ∈ B.e '' O := by
      refine ⟨axis a,⟨B.center_in ha,?_⟩,hsa⟩
      simpa [axis] using ha'
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hEO.preimage C.gamma_continuous) s hOs
    refine ⟨ε,hε,?_⟩
    intro u hu
    have hseg (v : ℝ) (hv : v ∈ uIcc s u) : C.gamma v ∈ B.e '' O := by
      apply hball
      have hc : Convex ℝ (ball s ε) := convex_ball _ _
      exact (convex_iff_ordConnected.mp hc).uIcc_subset (mem_ball_self hε) hu hv
    have hBox (v : ℝ) (hv : v ∈ uIcc s u) : C.gamma v ∈ B.e '' B.box :=
      image_mono (fun _ h => B.openBox_sub h.1) (hseg v hv)
    have hsRead : C.read (B.e (axis 0)) s = axis a := by
      unfold read
      change B.e5.symm (C.gamma s) = axis a
      rw [← hsa]
      exact B.e5.toOpenPartialHomeomorph.left_inv (B.box_source5 (B.openBox_sub (B.center_in ha)))
    let y := C.read (B.e (axis 0)) u
    have hzero (i : Fin 5) (hi : i ≠ 0) : y i = 0 :=
      C.coord_zero hBox hi (by rw [hsRead]; simp [axis,hi])
    have hyAx : y = axis (y 0) := by
      ext i
      by_cases hi : i = 0
      · subst i; simp [axis]
      · simp [axis,hi,hzero i hi]
    have hyInt : y 0 ∈ Icc (-B.r) B.r := by
      obtain ⟨z,hz,hze⟩ := hseg u right_mem_uIcc
      have hread : y = z := by
        change B.e5.symm (C.gamma u) = z
        rw [← hze]
        exact B.e5.toOpenPartialHomeomorph.left_inv
          (B.box_source5 (B.openBox_sub hz.1))
      rw [hread]
      exact Ioo_subset_Icc_self hz.2
    exact ⟨y,⟨y 0,hyInt,hyAx.symm⟩,B.write_read_box (hBox u right_mem_uIcc)⟩
  have h0 : (0:ℝ) ∈ K := by
    refine ⟨axis 0,⟨0,⟨by linarith [B.r_pos],B.r_pos.le⟩,rfl⟩,?_⟩
    exact (C.flow.initial _).symm
  have huniv : K = univ := IsClopen.eq_univ ⟨hKc,hKo⟩ ⟨0,h0⟩
  change t ∈ K
  rw [huniv]
  exact mem_univ t

end B2CProductCubicStripR3b
end Poincare4D.B2S
