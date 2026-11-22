import B2CProductAxisOrbitR3b
import B2CProductCubicBackgroundR3b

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

private theorem hfive : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ B.T.val.f :=
  fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr B.T.val.smooth

theorem connecting_height {x : ProductNativeR3b}
    (hp : Tendsto (fun t => C.flow.flow t x) atTop (𝓝 B.p))
    (hq : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 B.q))
    (t : ℝ) : B.T.val.f B.p < B.T.val.f (C.flow.flow t x) ∧
      B.T.val.f (C.flow.flow t x) < B.T.val.f B.q := by
  let f := fun t : ℝ => B.T.val.f (C.flow.flow t x)
  have hanti := C.flow.f_flow_antitone (hfive (B := B)) x
  have hPh : Tendsto f atTop (𝓝 (B.T.val.f B.p)) := (B.T.val.smooth.continuous.tendsto _).comp hp
  have hQh : Tendsto f atBot (𝓝 (B.T.val.f B.q)) := (B.T.val.smooth.continuous.tendsto _).comp hq
  have hlo (s : ℝ) : B.T.val.f B.p ≤ f s :=
    le_of_tendsto hPh (eventually_atTop.mpr ⟨s,fun u h => hanti h⟩)
  have hhi (s : ℝ) : f s ≤ B.T.val.f B.q :=
    ge_of_tendsto hQh (eventually_atBot.mpr ⟨s,fun u h => hanti h⟩)
  have hP : B.p ∈ B.critPair :=
    (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mpr (Or.inl rfl)
  have hQ : B.q ∈ B.critPair :=
    (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mpr (Or.inr rfl)
  have hne (y : ProductNativeR3b) (hy : y ∈ B.critPair) :
      C.flow.flow t x ≠ y := by
    intro he
    have hx : x = y := C.flow.flow_injective t (he.trans (C.flow.flow_crit hy t).symm)
    have hc : (fun u => C.flow.flow u x) = fun _ => y := funext fun u => by
      rw [hx,C.flow.flow_crit hy u]
    rw [hc] at hp hq
    exact B.distinct_pq ((tendsto_nhds_unique tendsto_const_nhds hp).symm.trans
      (tendsto_nhds_unique tendsto_const_nhds hq))
  have hn : C.flow.flow t x ∉ B.critPair := by
    intro hm
    rcases (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mp hm with hp' | hq'
    · exact hne B.p hP hp'
    · exact hne B.q hQ hq'
  have hb : f t ∈ Icc productBirthOuterA productBirthOuterB :=
    ⟨B.p_in_band.1.le.trans (hlo t),(hhi t).trans B.q_in_band.2.le⟩
  have hneg := C.strip.neg _ hb hn
  have hd := C.flow.hasDerivAt_f_flow (hfive (B := B)) x t
  have hStrictLo : B.T.val.f B.p < f t := by
    refine lt_of_le_of_ne (hlo t) fun he => ?_
    have hm : IsLocalMin f t := IsMinOn.isLocalMin
      (s := univ) (fun u _ => he.symm ▸ hlo u) Filter.univ_mem
    exact (ne_of_lt hneg) (hd.deriv.symm.trans hm.deriv_eq_zero)
  have hStrictHi : f t < B.T.val.f B.q := by
    refine lt_of_le_of_ne (hhi t) fun he => ?_
    have hm : IsLocalMax f t := IsMaxOn.isLocalMax
      (s := univ) (fun u _ => he.symm ▸ hhi u) Filter.univ_mem
    exact (ne_of_lt hneg) (hd.deriv.symm.trans hm.deriv_eq_zero)
  exact ⟨hStrictLo,hStrictHi⟩

theorem read_limit_at_center {x : ProductNativeR3b} {l : Filter ℝ}
    {s : ℝ} (hs : s ∈ Icc (-B.r) B.r)
    (h : Tendsto (fun t => C.flow.flow t x) l (𝓝 (B.e (axis s)))) :
    Tendsto (C.read x) l (𝓝 (axis s)) := by
  have hsrc := B.box_source5 (B.openBox_sub (B.center_in hs))
  have hc := (B.e5.symm.contMDiffOn.contMDiffAt
    (B.e5.open_target.mem_nhds (B.e5.map_source hsrc))).continuousAt
  have he : B.e5.symm (B.e (axis s)) = axis s :=
    B.e5.toOpenPartialHomeomorph.left_inv hsrc
  rw [← he]
  exact hc.tendsto.comp h

theorem positive_coords_vanish_early {x : ProductNativeR3b} {s : ℝ}
    (hq : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 B.q))
    (hmem : MapsTo (fun t => C.flow.flow t x) (Iic s) (B.e '' B.box))
    {i : Fin 5} (hi : i = 3 ∨ i = 4) :
    C.read x s i = 0 := by
  let f := fun t => (C.read x t i)^2
  have hs : (-B.r : ℝ) ∈ Icc (-B.r) B.r := ⟨le_rfl,by linarith [B.r_pos]⟩
  have hr := C.read_limit_at_center hs hq
  have hr0 : Tendsto f atBot (𝓝 (0 : ℝ)) := by
    have he := ((continuous_apply i).tendsto (axis (-B.r))).comp hr
    have hn : i ≠ 0 := by rcases hi with h | h <;> rw [h] <;> decide
    simpa [f,axis,hn] using he.pow 2
  have hder (t : ℝ) (ht : t ≤ s) :=
    (C.coord_deriv (hmem ht) i).pow 2
  have hAnti : AntitoneOn f (Iic s) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic s)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Iic] at ht
      exact (hder t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      have hd := hder t ht.le
      change HasDerivAt f _ t at hd
      change deriv f t ≤ 0
      rw [hd.deriv]
      have hn : i ≠ 0 := by rcases hi with h | h <;> rw [h] <;> decide
      obtain ⟨k,hk,he⟩ := (C.velocity _ (B.read_image_box (hmem (mem_Iic.mpr (mem_Iio.mp ht).le)))).2 i hn
      change C.fieldInChart (C.read x t) i = k * birthTransverseSign i * C.read x t i at he
      rw [he]
      have hsign : birthTransverseSign i = -1 := by rcases hi with h | h <;> rw [h] <;> norm_num [birthTransverseSign]
      rw [hsign]
      norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      change 2 * C.read x t i * (k * (-1) * C.read x t i) ≤ 0
      calc
        2 * C.read x t i * (k * (-1) * C.read x t i) =
            -(2 * k * (C.read x t i)^2) := by ring
        _ ≤ 0 := neg_nonpos.mpr (by positivity)
  have hle : f s ≤ 0 := ge_of_tendsto hr0
    (eventually_atBot.mpr ⟨s,fun t ht => hAnti (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht⟩)
  change (C.read x s i)^2 ≤ 0 at hle
  nlinarith

/-- A connecting trajectory cannot leave the cubic box after its upper end.
The two expanding coordinates are the only possible transverse exit.
At that wall the height is already below the lower critical level. -/
theorem connecting_in_box {x : ProductNativeR3b}
    (hp : Tendsto (fun t => C.flow.flow t x) atTop (𝓝 B.p))
    (hq : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 B.q))
    (t : ℝ) : C.flow.flow t x ∈ B.e '' B.openBox := by
  have hqIn : B.q ∈ B.e '' B.openBox :=
    ⟨axis (-B.r),B.center_in ⟨le_rfl,by linarith [B.r_pos]⟩,rfl⟩
  obtain ⟨s,hs⟩ := eventually_atBot.mp (hq.eventually (B.image_openBox_open.mem_nhds hqIn))
  by_cases ht : t ≤ s
  · exact hs t ht
  · by_contra hbad
    have hcont : Continuous (fun u => C.flow.flow u x) :=
      (C.flow.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous
    obtain ⟨k,hk,hFront,hPre⟩ := b2c_first_exitR3b B.image_openBox_open hcont
      (hs s le_rfl) (le_of_not_ge ht) hbad
    have hPre' : MapsTo (fun u => C.flow.flow u x) (Icc s k) (B.e '' B.box) :=
      fun _ hu => closure_minimal (image_mono B.openBox_sub) B.compact_box_patch.isClosed (hPre hu)
    have hStart : C.read x s ∈ B.openBox := B.read_image_openBox (hs s le_rfl)
    have hZero (i : Fin 5) (hi : i = 3 ∨ i = 4) : C.read x k i = 0 := by
      have hn : i ≠ 0 := by rcases hi with h | h <;> rw [h] <;> decide
      apply C.coord_zero (by rw [uIcc_of_le hk.1.le]; exact hPre') hn
      exact C.positive_coords_vanish_early hq
        (fun u hu => image_mono B.openBox_sub (hs u hu)) hi
    let y := C.read x k
    have hy : y ∈ B.box := B.read_image_box (hPre' ⟨hk.1.le,le_rfl⟩)
    have hEq : B.e y = C.flow.flow k x := B.write_read_box (hPre' ⟨hk.1.le,le_rfl⟩)
    have hHeight := (C.connecting_height hp hq k).1
    rw [← hEq,B.box_height hy,B.p_height] at hHeight
    have hUpper : y 0 < 2*B.r := by
      have hr : C.read x s 0 < 2*B.r := hStart.1.2
      obtain ⟨M,hM,hrM⟩ := exists_between (max_lt hr (show B.r < 2*B.r by linarith [B.r_pos]))
      have h := b2c_scalar_upper_barrierR3b
        ((continuous_apply 0).comp_continuousOn (C.read_continuousOn hPre'))
        ((le_max_left _ _).trans hM.le) hk.1.le ?_
      · exact h.trans_lt hrM
      · intro u hu hh
        have hd := C.coord_deriv (hPre' (Ioo_subset_Icc_self hu)) 0
        refine ⟨hd.differentiableAt,?_⟩
        change deriv (fun t => C.read x t 0) u ≤ 0
        rw [hd.deriv]
        obtain ⟨c,hc,he⟩ := (C.velocity _
          (B.read_image_box (hPre' (Ioo_subset_Icc_self hu)))).1
        change C.fieldInChart (C.read x u) 0 = c*(B.r^2-(C.read x u 0)^2) at he
        rw [he]
        apply mul_nonpos_of_nonneg_of_nonpos hc.le
        have hpos : B.r < C.read x u 0 := (le_max_right _ _).trans_lt (hM.trans hh)
        exact sub_nonpos.mpr (sq_le_sq' (by linarith [B.r_pos]) hpos.le)
    have hLower : -2*B.r < y 0 := by
      refine lt_of_le_of_ne hy.1.1 (fun h => ?_)
      have h0 : y 0 = -2*B.r := h.symm
      simp only [birth,h0,show y 3 = 0 from hZero 3 (Or.inl rfl),
        show y 4 = 0 from hZero 4 (Or.inr rfl)] at hHeight
      nlinarith [sq_nonneg (y 1),sq_nonneg (y 2)]
    have hRadius : ‖(literalCoordinates y).2‖ < B.d := by
      have hle : ‖(literalCoordinates y).2‖ ≤ B.d := by
        simpa only [mem_closedBall,dist_zero_right] using hy.2
      refine lt_of_le_of_ne hle (fun h => ?_)
      have hsq := birth_transverse_norm_sqR3b y
      rw [h,show y 3 = 0 from hZero 3 (Or.inl rfl),show y 4 = 0 from hZero 4 (Or.inr rfl)] at hsq
      have hf : y 0^3 - 3*B.r^2*y 0 ≤ 2*B.r^3 := by
        nlinarith [mul_nonneg (sq_nonneg (y 0 + B.r)) (sub_nonneg.mpr hUpper.le)]
      simp only [birth,show y 3 = 0 from hZero 3 (Or.inl rfl),
        show y 4 = 0 from hZero 4 (Or.inr rfl)] at hHeight
      have hp' := B.width_square
      nlinarith
    apply hFront.2
    rw [B.image_openBox_open.interior_eq]
    exact ⟨y,⟨⟨hLower,hUpper⟩,by simpa only [mem_ball,dist_zero_right] using hRadius⟩,hEq⟩

end B2CProductCubicStripR3b
end Poincare4D.B2S
