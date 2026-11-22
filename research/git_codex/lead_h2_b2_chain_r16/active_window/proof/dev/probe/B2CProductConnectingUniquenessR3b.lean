import B2CProductConnectingConfinementR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} (C : B2CProductCubicStripR3b B)

theorem connecting_unique {x : ProductNativeR3b}
    (hp : Tendsto (fun t => C.flow.flow t x) atTop (𝓝 B.p))
    (hq : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 B.q)) :
    ∃ t : ℝ, x = C.gamma t := by
  have hbox (t : ℝ) : C.flow.flow t x ∈ B.e '' B.box :=
    image_mono B.openBox_sub (C.connecting_in_box hp hq t)
  have hP : Tendsto (C.read x) atTop (𝓝 (axis B.r)) := C.read_limit_at_center
    ⟨by linarith [B.r_pos],le_rfl⟩ hp
  have hQ : Tendsto (C.read x) atBot (𝓝 (axis (-B.r))) := C.read_limit_at_center
    ⟨le_rfl,by linarith [B.r_pos]⟩ hq
  have hnegAxis (t : ℝ) {i : Fin 5} (hi : i = 1 ∨ i = 2) : C.read x t i = 0 := by
    let f := fun t => (C.read x t i)^2
    have h0 : Tendsto f atTop (𝓝 (0 : ℝ)) := by
      have h := ((continuous_apply i).tendsto (axis B.r)).comp hP
      have hn : i ≠ 0 := by rcases hi with h | h <;> rw [h] <;> decide
      simpa [f,axis,hn] using h.pow 2
    have hmono : Monotone f := by
      apply monotone_of_deriv_nonneg
      · exact fun u => ((C.coord_deriv (hbox u) i).pow 2).differentiableAt
      · intro u
        have hd := (C.coord_deriv (hbox u) i).pow 2
        change HasDerivAt f _ u at hd
        rw [hd.deriv]
        have hn : i ≠ 0 := by rcases hi with h | h <;> rw [h] <;> decide
        obtain ⟨k,hk,he⟩ := (C.velocity _ (B.read_image_box (hbox u))).2 i hn
        change C.fieldInChart (C.read x u) i = k*birthTransverseSign i*C.read x u i at he
        rw [he]
        have hs : birthTransverseSign i = 1 := by simp [birthTransverseSign,hi]
        rw [hs]
        norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
        change 0 ≤ 2 * C.read x u i * (k * 1 * C.read x u i)
        calc
          0 ≤ 2*k*(C.read x u i)^2 := by positivity
          _ = _ := by ring
    have hle : f t ≤ 0 := ge_of_tendsto h0
      (eventually_atTop.mpr ⟨t,fun _ hu => hmono hu⟩)
    change (C.read x t i)^2 ≤ 0 at hle
    nlinarith
  have hposAxis (t : ℝ) {i : Fin 5} (hi : i = 3 ∨ i = 4) : C.read x t i = 0 :=
    C.positive_coords_vanish_early hq (fun u _ => hbox u) hi
  have hP0 : Tendsto (fun u => C.read x u 0) atTop (𝓝 B.r) := by
    simpa [axis,Function.comp_def] using ((continuous_apply (0 : Fin 5)).tendsto (axis B.r)).comp hP
  have hQ0 : Tendsto (fun u => C.read x u 0) atBot (𝓝 (-B.r)) := by
    simpa [axis,Function.comp_def] using ((continuous_apply (0 : Fin 5)).tendsto (axis (-B.r))).comp hQ
  obtain ⟨v,hv⟩ := eventually_atTop.mp (hP0.eventually (Ioi_mem_nhds B.r_pos))
  obtain ⟨u,hu⟩ := eventually_atBot.mp (hQ0.eventually (Iio_mem_nhds (neg_lt_zero.mpr B.r_pos)))
  let a := min u v
  have hab : a ≤ v := min_le_right _ _
  have hs : 0 ∈ Icc (C.read x a 0) (C.read x v 0) :=
    ⟨(hu _ (min_le_left _ _)).le,(hv _ le_rfl).le⟩
  obtain ⟨k,_,hk⟩ := intermediate_value_Icc hab
    ((continuous_apply 0).comp_continuousOn
      (C.read_continuousOn (fun t _ => hbox t))) hs
  have hk' : C.read x k 0 = 0 := hk
  have hy : C.read x k = axis 0 := by
    ext i
    fin_cases i
    · simpa [axis] using hk'
    · simpa [axis] using hnegAxis k (Or.inl rfl)
    · simpa [axis] using hnegAxis k (Or.inr rfl)
    · simpa [axis] using hposAxis k (Or.inl rfl)
    · simpa [axis] using hposAxis k (Or.inr rfl)
  have he : B.e (C.read x k) = C.flow.flow k x := B.write_read_box (hbox k)
  rw [hy] at he
  refine ⟨-k,?_⟩
  unfold gamma
  rw [he,C.flow.flow_neg_flow]

end B2CProductCubicStripR3b
end Poincare4D.B2S
