import B2CSignedBirthConfinementR3b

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

private theorem cluster_eq_of_limit {X I : Type} [TopologicalSpace X] [T2Space X]
    {l : Filter I} {u : I → X} {a b : X} (h : MapClusterPt a l u)
    (ht : Tendsto u l (𝓝 b)) : a = b := by
  let F := 𝓝 a ⊓ map u l
  haveI : NeBot F := h.clusterPt
  exact tendsto_nhds_unique (show Tendsto (id : X → X) F (𝓝 a) from
    map_id.le.trans inf_le_left)
    (show Tendsto (id : X → X) F (𝓝 b) from map_id.le.trans (inf_le_right.trans ht))

namespace B2CProductCubicStripR3b
variable {B : B2CProductBornStateR3b} {C : B2CProductCubicStripR3b B}
  {b : Bool} {x : ProductNativeR3b}

/-- A confined section orbit has exactly one possible cluster point.
For every cluster point the old height is constant along its whole
trajectory, by shifting the signed Lyapunov limit by a fixed time. -/
theorem signed_section_limit (h : C.SectionStart b x) :
    Tendsto (C.signedFlow b x) atTop (𝓝 (if b then B.q else B.p)) := by
  let σ := birthTimeSignR3b b
  have hσ : σ * σ = 1 := by simpa [σ,pow_two] using birthTimeSign_sqR3b b
  have hσ0 : σ ≠ 0 := by intro he; simp [he] at hσ
  let K := B.e '' B.box
  have hK : IsCompact K := B.compact_box_patch
  have hmem : ∀ᶠ t in atTop, C.signedFlow b x t ∈ K :=
    (eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      image_mono B.openBox_sub (C.signed_section_confined h ht)
  have hBound : BddBelow (range (C.signedHeight b x)) := by
    refine ⟨-(1/2),?_⟩
    rintro _ ⟨t,rfl⟩
    have hr := B.T.val.range _ (show C.signedFlow b x t ∈ productTriadR2.carrier from mem_univ _)
    cases b <;> simp [signedHeight,birthTimeSignR3b] <;> linarith [hr.1,hr.2]
  let ℓ : ℝ := ⨅ t, C.signedHeight b x t
  have hlim : Tendsto (C.signedHeight b x) atTop (𝓝 ℓ) :=
    tendsto_atTop_ciInf (C.signedHeight_antitone b x) hBound
  have hℓ : ℓ ≤ 0 := (ciInf_le hBound 0).trans_eq h.height
  apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
  intro y hy hycl
  have hConst (s : ℝ) : σ * (B.T.val.f (C.flow.flow s y) - 1/2) = ℓ := by
    let g : ProductNativeR3b → ℝ := fun z => σ * (B.T.val.f (C.flow.flow s z) - 1/2)
    have hg : Continuous g := continuous_const.mul
      ((B.T.val.smooth.continuous.comp (C.flow.continuous_flow s)).sub continuous_const)
    have hcl : MapClusterPt (g y) atTop (g ∘ C.signedFlow b x) :=
      hycl.continuousAt_comp hg.continuousAt
    have hshift : Tendsto (fun t : ℝ => t+σ*s) atTop atTop :=
      tendsto_atTop_add_const_right _ (σ*s) tendsto_id
    have he : g ∘ C.signedFlow b x = C.signedHeight b x ∘ (fun t : ℝ => t+σ*s) := by
      funext t
      dsimp [g,signedFlow,signedHeight,σ]
      rw [C.flow.add]
      have hsum : birthTimeSignR3b b*t+s = birthTimeSignR3b b*(t+birthTimeSignR3b b*s) := by
        change σ*t+s = σ*(t+σ*s)
        calc
          _ = σ*t+(σ*σ)*s := by rw [hσ,one_mul]
          _ = _ := by ring
      rw [hsum]
    exact cluster_eq_of_limit hcl (he.symm ▸ hlim.comp hshift)
  have hyL : σ * (B.T.val.f y - 1/2) = ℓ := by
    simpa only [C.flow.initial] using hConst 0
  have hfC : (fun s => B.T.val.f (C.flow.flow s y)) = fun _ => B.T.val.f y := by
    funext s
    have hh := mul_left_cancel₀ hσ0 ((hConst s).trans hyL.symm)
    linarith
  have hBand : B.T.val.f y ∈ Icc productBirthOuterA productBirthOuterB := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact Ioo_subset_Icc_self (B.born_points_in_band hz)
  have hcrit : y ∈ B.critPair := by
    by_contra hn
    have hs : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ B.T.val.f :=
      fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr B.T.val.smooth
    have hd := C.flow.hasDerivAt_f_flow hs y 0
    rw [hfC,C.flow.initial] at hd
    have hneg := C.strip.neg y hBand hn
    exact (ne_of_lt hneg) (hd.deriv.symm.trans (deriv_const (0:ℝ) (B.T.val.f y)))
  have hcases := (mem_b2cPairFinsetR3b (P := Sphere4) (U := productCapR2)).mp hcrit
  have hr3 : 0 < B.r^3 := pow_pos B.r_pos _
  cases b
  · rcases hcases with hp' | hq'
    · exact hp'
    · rw [hq',B.q_height] at hyL
      change 1*(1/2+2*B.r^3-1/2) = ℓ at hyL
      linarith
  · rcases hcases with hp' | hq'
    · rw [hp',B.p_height] at hyL
      change (-1)*(1/2-2*B.r^3-1/2) = ℓ at hyL
      linarith
    · exact hq'

theorem section_descends (h : C.SectionStart false x) :
    Tendsto (fun t => C.flow.flow t x) atTop (𝓝 B.p) := by
  have hh := C.signed_section_limit h
  have he : C.signedFlow false x = fun t => C.flow.flow t x := by
    funext t
    simp [signedFlow,birthTimeSignR3b]
  rwa [he] at hh

theorem section_ascends (h : C.SectionStart true x) :
    Tendsto (fun t => C.flow.flow t x) atBot (𝓝 B.q) := by
  have hT : Tendsto (fun t => C.flow.flow (-t) x) atTop (𝓝 B.q) := by
    have hh := C.signed_section_limit h
    have he : C.signedFlow true x = fun t => C.flow.flow (-t) x := by
      funext t
      simp [signedFlow,birthTimeSignR3b]
    rwa [he] at hh
  simpa only [Function.comp_def,neg_neg] using hT.comp
    (show Tendsto (fun t : ℝ => -t) atBot atTop from tendsto_neg_atBot_atTop)

end B2CProductCubicStripR3b
end Poincare4D.B2S
