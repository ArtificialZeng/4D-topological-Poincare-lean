import B2CStatementsR3b
import B2CActiveCancellationR3

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {A : AdmissibleInputR3 D}
  {S : AdmissibleState A} {p q : W U}

omit [T2Space P] in
/-- Constancy in the flow-direction of a cutoff is actual constancy on
every segment whose old heights are in the active band. -/
theorem band_cutoff_constant_on_flowR3b (C : B2CBandCutoffR3b A S p q)
    {x : W U} {t : ℝ} (hx : S.val.f x ∈ Ioo C.a C.b)
    (hy : S.val.f (C.flow.flow t x) ∈ Ioo C.a C.b) :
    C.cutoff (C.flow.flow t x) = C.cutoff x := by
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth
  have hant := C.flow.f_flow_antitone hf x
  have h₀ : S.val.f (C.flow.flow 0 x) ∈ Ioo C.a C.b := by simpa only [C.flow.initial] using hx
  have hband (s : ℝ) (hs : s ∈ uIcc 0 t) : S.val.f (C.flow.flow s x) ∈ Ioo C.a C.b :=
    (show OrdConnected (Ioo C.a C.b) by infer_instance).uIcc_subset h₀ hy (hant.mapsTo_uIcc hs)
  let f : ℝ → ℝ := fun s => C.cutoff (C.flow.flow s x)
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt f 0 s := by
    have hdμ := (C.smooth.contMDiffAt ((isOpen_Ioo.preimage S.val.smooth.continuous).mem_nhds
      (hband s hs))).mdifferentiableAt (by simp)
    rw [hasDerivAt_iff_hasFDerivAt]
    apply (hasMFDerivAt_iff_hasFDerivAt.mp (hdμ.hasMFDerivAt.comp s (C.flow.integral x s))).congr_fderiv
    apply ContinuousLinearMap.ext_ring
    change mfderiv fiveModel 𝓘(ℝ,ℝ) C.cutoff (C.flow.flow s x)
      ((1 : ℝ) • C.strip.V (C.flow.flow s x)) = (1 : ℝ) • (0 : ℝ)
    rw [one_smul,one_smul]
    exact C.constant_in_flow_direction _ (hband s hs)
  have hval := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : ℝ)) (fun u hu => (hd u hu).hasDerivWithinAt)
    (C := 0) (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
  have he : f t = f 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hval))
  simpa only [f,C.flow.initial] using he

/-- The germ at the selected regular section is transported to every
protected active side point by the same smooth old flow. -/
theorem band_cutoff_germ_on_sideR3b (C : B2CBandCutoffR3b A S p q)
    {x : W U} (hx : x ∈ A.side) (hwin : S.val.f x ∈ Ioo C.a C.b) :
    ∀ᶠ y in 𝓝 x, C.cutoff y = 0 := by
  let t := D.base x - C.c
  have hab : C.a < C.b := C.c_in.1.trans C.c_in.2
  have ht : t ∈ Icc (D.base x - C.b) (D.base x - C.a) :=
    ⟨by dsimp [t]; linarith [C.c_in.2],by dsimp [t]; linarith [C.c_in.1]⟩
  have hAt := b2c_flow_agrees_on_active_side_segment A C.flow C.band hab hx
    (Ioo_subset_Icc_self hwin) t ht
  have hft : S.val.f (C.flow.flow t x) = C.c := by rw [hAt.2]; simp [t]
  have hμ := C.side_slice_germ _ hAt.1 hft
  have hcond : ∀ᶠ y in 𝓝 x, S.val.f y ∈ Ioo C.a C.b :=
    S.val.smooth.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hwin.1 hwin.2)
  have hcont := (C.flow.continuous_flow t).continuousAt (x := x)
  have hcomp : ContinuousAt (fun y => S.val.f (C.flow.flow t y)) x :=
    S.val.smooth.continuous.continuousAt.comp hcont
  have hwin' : S.val.f (C.flow.flow t x) ∈ Ioo C.a C.b := hft.symm ▸ C.c_in
  have hcond' : ∀ᶠ y in 𝓝 x, S.val.f (C.flow.flow t y) ∈ Ioo C.a C.b :=
    hcomp.preimage_mem_nhds (Ioo_mem_nhds hwin'.1 hwin'.2)
  filter_upwards [hcond,hcond',hcont.tendsto.eventually hμ] with y hy hy' hz
  exact (band_cutoff_constant_on_flowR3b C hy hy').symm.trans hz

theorem band_cutoff_room_germR3b (C : B2CBandCutoffR3b A S p q)
    {x : W U} (hx : x ∉ originalCancellationRoom D) (hwin : S.val.f x ∈ Ioo C.a C.b) :
    ∀ᶠ y in 𝓝 x, C.cutoff y = 0 := by
  by_cases hC : x ∈ Z.carrier
  · have hN : x ∈ closure D.N := by
      by_contra hN
      have hI : x ∉ interior Z.carrier := fun h => hx ⟨h,hN⟩
      exact hN (subset_closure (A.frontier_in ⟨subset_closure hC,hI⟩))
    exact band_cutoff_germ_on_sideR3b C
      (b2c_active_fixed_point_side A ⟨hN,hC⟩ C.band.a_in C.band.b_in (Ioo_subset_Icc_self hwin)) hwin
  · have ho : IsOpen (Z.carrierᶜ) := Z.compact.isClosed.isOpen_compl
    filter_upwards [ho.mem_nhds hC] with y hy
    exact C.exterior_zero hy

/-- The active-strip cancellation leaf uses the derived clearance and
retains every surviving critical value. -/
theorem b2s7R3b_holds (A : AdmissibleInputR3 D) : B2S7R3b A := by
  intro S C B X
  exact b2s7R3_of_active_strip A B X

end Poincare4D.B2S
