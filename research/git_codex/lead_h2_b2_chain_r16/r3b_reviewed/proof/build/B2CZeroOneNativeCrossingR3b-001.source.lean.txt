import B2CZeroOneSectionR3b
import B2CZeroOneUniquenessR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology TopologicalSpace Function Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

private def crossing_with_zero_one_sections
    (γ : ℝ → W U)
    (hOrbit : ∀ t a, γ (t+a) = C.flow.flow t (γ a))
    (hP : Tendsto γ atTop (𝓝 C.p)) (hQ : Tendsto γ atBot (𝓝 C.q))
    (hTube : range γ ⊆ C.tube)
    (hUnique : ∀ x : W U,
      Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p) →
      Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q) → ∃ a, x = γ a)
    (hCrit : ∀ x, S.f x ∈ Ioo C.a C.b →
      (IsCriticalPointAt nativeModel S.f x ↔ x = C.p ∨ x = C.q))
    (hZero : Index S C.q - 1 = 0) (hUltra : Tendsto (fun t => C.flow.flow t (γ 0)) atBot (𝓝 C.q))
    (m : ℕ) (hm : m = 5 - Index S C.p - 1)
    (v : (Fin m → ℝ) → W U)
    (hV : ContMDiff 𝓘(ℝ,Fin m → ℝ) nativeModel ∞ v) (hv : v 0 = γ 0)
    (hLev : ∀ z, S.f (v z) = S.f (γ 0))
    (hLim : ∀ z, Tendsto (fun t => C.flow.flow t (v z)) atTop (𝓝 C.p))
    (hInj : Injective (mfderiv 𝓘(ℝ,Fin m → ℝ) nativeModel v 0))
    (hRange : LinearMap.range (mfderiv 𝓘(ℝ,Fin m → ℝ) nativeModel v 0).toLinearMap =
      LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (γ 0)).toLinearMap) :
    OneCrossing C := by
  subst m
  refine { gamma := γ
           orbit := hOrbit
           lower_limit := hP
           upper_limit := hQ
           in_tube := hTube
           unique := hUnique
           critical_exact := hCrit
           u := fun _ => γ 0
           v := v
           u_smooth := contMDiff_const
           v_smooth := hV
           u_zero := rfl
           v_zero := hv
           u_level := fun _ _ => rfl
           v_level := fun z _ => hLev z
           u_limit := fun _ _ => hUltra
           v_limit := fun z _ => hLim z
           u_immersion := ?_
           v_immersion := hInj
           transverse := ?_ }
  · intro y z _
    change (y : Fin (Index S C.q - 1) → ℝ) = (z : Fin (Index S C.q - 1) → ℝ)
    funext i
    exact Fin.elim0 (Fin.cast hZero i)
  · rw [mfderiv_const]
    simpa using hRange

/-- The isolated native good pair gives the whole B2 crossing. This
adapter needs the actual isolated ambient critical set and a compact
tube for the connecting orbit. It produces uniqueness and both sections. -/
theorem oneCrossing_of_native_zero_one_good_pairR3b
    {ε : ℝ} (hε : 0 < ε) (hIndex : Index S C.p = 0)
    (hRadii : 2*ε < C.strip.rm C.q (by simp)^2)
    (H : C.flow.nativeGoodPairAt ε C.p C.q (by simp) (by simp))
    (hCrit : ∀ x, S.f x ∈ Ioo C.a C.b →
      (IsCriticalPointAt nativeModel S.f x ↔ x = C.p ∨ x = C.q))
    (hTube : ∀ x : W U, Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p) →
      Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q) →
      range (fun t => C.flow.flow t x) ⊆ C.tube) :
    Nonempty (OneCrossing C) := by
  let hp : C.p ∈ ({C.p,C.q} : Finset (W U)) := by simp
  let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
  obtain ⟨hp₀,hq₁,i,hIn,hOut⟩ := H
  let x := (C.strip.chart C.q hq).χ
    (NativeBridgeArmGeometry.armPt (C.strip.chart C.q hq) hq₁ ε i)
  let γ := fun t => C.flow.flow t x
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hP : Tendsto γ atTop (𝓝 C.p) := indexZeroBasin_limitR3b C.flow hp hp₀ hIn
  have hQ : Tendsto γ atBot (𝓝 C.q) := indexOne_arm_backward_limitR3b C.flow hf hq hq₁ hε hRadii i
  have hx0 : γ 0 = x := C.flow.initial x
  have hNotP : x ≠ C.p := by
    intro he
    have hLim : Tendsto γ atBot (𝓝 C.p) := by
      change Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.p)
      simpa only [he,C.flow.flow_crit hp] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => C.p) atBot (𝓝 C.p))
    exact C.distinct (tendsto_nhds_unique hLim hQ)
  have hNotQ : x ≠ C.q := by
    intro he
    have hLim : Tendsto γ atTop (𝓝 C.q) := by
      change Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.q)
      simpa only [he,C.flow.flow_crit hq] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => C.q) atTop (𝓝 C.q))
    exact C.distinct (tendsto_nhds_unique hP hLim)
  have hInc := C.flow.f_flow_antitone hf x
  have hpX : S.f C.p ≤ S.f x := le_of_tendsto (S.smooth.continuous.continuousAt.tendsto.comp hP)
    ((eventually_ge_atTop (0 : ℝ)).mono (fun t ht => by simpa only [Function.comp_apply,γ,C.flow.initial] using hInc ht))
  have hXq : S.f x ≤ S.f C.q := ge_of_tendsto (S.smooth.continuous.continuousAt.tendsto.comp hQ)
    ((eventually_le_atBot (0 : ℝ)).mono (fun t ht => by simpa only [Function.comp_apply,γ,C.flow.initial] using hInc ht))
  have hxBand : S.f x ∈ Ioo C.a C.b :=
    ⟨C.window.2.1.trans_le hpX,hXq.trans_lt C.window.2.2.2.1⟩
  have hxReg : ¬ IsCriticalPointAt nativeModel S.f x :=
    fun h => ((hCrit x hxBand).mp h).elim hNotP hNotQ
  have hPhys : nativeModel.IsInteriorPoint x := by
    obtain ⟨t,ht⟩ := (hP.eventually
      ((nativeModel.isOpen_interior (n := ∞) (by simp)).mem_nhds
        (state_critical_native_interior S C.pcrit))).exists
    exact (C.flow.flow_interior_iff x t).mp ht
  obtain ⟨v,hV,hv,hLev,hInj,hRange⟩ :=
    exists_native_level_section4R3b S hPhys hxReg (C.flow.isOpen_indexZeroBasin C.p hp) hIn
  have hZ : Index S C.q - 1 = 0 := by rw [C.adjacent,hIndex]
  have hm : 4 = 5 - Index S C.p - 1 := by rw [hIndex]
  have hOrbit (t a : ℝ) : γ (t+a) = C.flow.flow t (γ a) := by
    change C.flow.flow (t+a) x = C.flow.flow t (C.flow.flow a x)
    rw [C.flow.add,add_comm]
  refine ⟨crossing_with_zero_one_sections γ hOrbit
    hP hQ (hTube x hP hQ)
    (fun _ hpx hqx => zero_one_good_pair_unique_orbitR3b C.flow hf hp hq C.distinct hp₀ hq₁
      hε hRadii i hOut hpx hqx)
    hCrit hZ (by rwa [hx0]) 4 hm v hV (hv.trans hx0.symm)
    (fun z => (hLev z).2.trans (congrArg S.f hx0).symm)
    (fun z => indexZeroBasin_limitR3b C.flow hp hp₀ (hLev z).1)
    hInj ?_⟩
  rw [hx0]
  exact hRange

#print axioms oneCrossing_of_native_zero_one_good_pairR3b

end Poincare4D.B2S.StandaloneR3b
