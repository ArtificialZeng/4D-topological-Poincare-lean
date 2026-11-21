import DGPJetStability
import DGPCompactCompare

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Topology.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem model_mfderiv_eq_of_eventuallyEq {E E' H H' M M' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H' M'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {f g : M → M'} {z : M} (h : f =ᶠ[𝓝 z] g) :
    @Eq (E →L[ℝ] E') (mfderiv I J f z) (mfderiv I J g z) := by
  ext v
  exact congrArg (fun L : E →L[ℝ] E' => L v) (h.mfderiv_eq (I := I) (I' := J))

theorem chart_read_rank_iff (d : NativeChart U) {f : ℂ → W U} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ,ℂ) nativeModel f z) (hz : f z ∈ d.source) :
    Injective (fderiv ℝ (d ∘ f) z) ↔ Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel f z) := by
  have hd : MDifferentiableAt nativeModel 𝓘(ℝ,nativeCoords) d (f z) :=
    ((d.contMDiffOn _ hz).contMDiffAt (d.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,nativeCoords) nativeModel d.symm (d (f z)) :=
    ((d.symm.contMDiffOn _ (d.map_source hz)).contMDiffAt
      (d.open_target.mem_nhds (d.map_source hz))).mdifferentiableAt (by simp)
  have ha : f =ᶠ[𝓝 z] d.symm ∘ (d ∘ f) := by
    filter_upwards [hf.continuousAt.eventually_mem (d.open_source.mem_nhds hz)] with w hw
    exact (d.left_inv hw).symm
  have hForward := mfderiv_comp z hd hf
  have hReverse := mfderiv_comp z he (hd.comp z hf)
  rw [← model_mfderiv_eq_of_eventuallyEq ha] at hReverse
  have hc : @Eq (ℂ →L[ℝ] nativeCoords)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,nativeCoords) (d ∘ f) z) (fderiv ℝ (d ∘ f) z) :=
    mfderiv_eq_fderiv
  rw [hc] at hForward hReverse
  constructor
  · intro h x y hxy
    apply h
    have hx := congrArg (fun l : ℂ →L[ℝ] nativeCoords => l x) hForward
    have hy := congrArg (fun l : ℂ →L[ℝ] nativeCoords => l y) hForward
    exact hx.trans ((congrArg (mfderiv nativeModel 𝓘(ℝ,nativeCoords) d (f z)) hxy).trans hy.symm)
  · intro h x y hxy
    apply h
    have hx := congrArg (fun l : ℂ →L[ℝ] nativeCoords => l x) hReverse
    have hy := congrArg (fun l : ℂ →L[ℝ] nativeCoords => l y) hReverse
    exact hx.trans ((congrArg (mfderiv 𝓘(ℝ,nativeCoords) nativeModel d.symm (d (f z))) hxy).trans
      hy.symm)

section Parameter
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem native_family_local_stability {F : A × ℂ → W U} {Ω : Set (A × ℂ)}
    (hΩ : IsOpen Ω) (hF : ContMDiffOn 𝓘(ℝ,A × ℂ) nativeModel ∞ F Ω)
    {p : A} {x : ℂ} (hx : (p,x) ∈ Ω) (hI : F (p,x) ∈ interiorStratum U)
    (hr : Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun z => F (p,z)) x)) :
    ∃ (V : Set A) (r : ℝ), IsOpen V ∧ p ∈ V ∧ 0 < r ∧ V ×ˢ ball x r ⊆ Ω ∧
      ∀ q ∈ V, InjOn (fun z => F (q,z)) (ball x r) ∧
        ∀ z ∈ ball x r, Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel (fun w => F (q,w)) z) := by
  rw [I3Middle.physical_interior_native] at hI
  obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hI
  let T := Ω ∩ F ⁻¹' d.source
  have hT : IsOpen T := hF.continuousOn.isOpen_inter_preimage hΩ d.open_source
  have hxT : (p,x) ∈ T := ⟨hx,hd⟩
  have hRead : ContDiffOn ℝ 2 (d ∘ F) T :=
    (contMDiffOn_iff_contDiffOn.mp (d.contMDiffOn.comp (hF.mono inter_subset_left)
      (fun _ hz => hz.2))).of_le (by simp)
  have hSlice (a : A) (z : ℂ) (hz : (a,z) ∈ Ω) :
      MDifferentiableAt 𝓘(ℝ,ℂ) nativeModel (fun w => F (a,w)) z := by
    have h := (hF _ hz).contMDiffAt (hΩ.mem_nhds hz)
    have hs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A × ℂ) ∞ (fun w : ℂ => (a,w)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (h.comp z hs.contMDiffAt).mdifferentiableAt (by simp)
  have hr' := (chart_read_rank_iff d (hSlice p x hx) hd).mpr hr
  obtain ⟨V,r,hV,hp,hr₀,hsub,hStable⟩ := model_family_local_stability hT hRead hxT hr'
  refine ⟨V,r,hV,hp,hr₀,hsub.trans inter_subset_left,?_⟩
  intro q hq
  obtain ⟨hj,hs⟩ := hStable q hq
  refine ⟨fun a ha b hb he => hj ha hb (congrArg d he),?_⟩
  intro z hz
  have hqz : (q,z) ∈ T := hsub ⟨hq,hz⟩
  exact (chart_read_rank_iff d (hSlice q z hqz.1) hqz.2).mp (hs z hz)

end Parameter
end Poincare4D.H1.Handle.DGP
