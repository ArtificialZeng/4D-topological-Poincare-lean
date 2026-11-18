import H1I3NativePeriodicWindows

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3NativePeriodic
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem regular_affine_germ {f k : ℝ → W U} {u c slope : ℝ}
    (hslope : slope ≠ 0)
    (hs : ContMDiffAt 𝓘(ℝ) nativeModel ∞ k (c+slope*u))
    (hr : mfderiv 𝓘(ℝ) nativeModel k (c+slope*u) 1 ≠ 0)
    (he : f =ᶠ[𝓝 u] fun v => k (c+slope*v)) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ f u ∧
      mfderiv 𝓘(ℝ) nativeModel f u 1 ≠ 0 := by
  let a : ℝ → ℝ := fun v => c+slope*v
  have ha : ContDiff ℝ ∞ a := by
    dsimp [a]
    fun_prop
  have hder : HasFDerivAt a (ContinuousLinearMap.toSpanSingleton ℝ slope) u := by
    simpa only [a,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm] using
      (ContinuousLinearMap.toSpanSingleton ℝ slope).hasFDerivAt.const_add c (x := u)
  refine ⟨(hs.comp u ha.contMDiff.contMDiffAt).congr_of_eventuallyEq he,?_⟩
  change f =ᶠ[𝓝 u] k ∘ a at he
  rw [he.mfderiv_eq, mfderiv_comp u (hs.mdifferentiableAt (by simp))
    (ha.contMDiff.contMDiffAt.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    hder.hasMFDerivAt.mfderiv]
  change (mfderiv 𝓘(ℝ) nativeModel k (a u)) ((1 : ℝ) • slope) ≠ 0
  intro hz
  let D := mfderiv 𝓘(ℝ) nativeModel k (a u)
  have hscalar : slope • (1 : TangentSpace 𝓘(ℝ) (a u)) = (1 : ℝ) • slope := by
    change slope * 1 = 1 * slope
    simp
  have h := D.map_smul slope (1 : TangentSpace 𝓘(ℝ) (a u))
  have hz' : D ((1 : ℝ) • slope) = 0 := hz
  rw [hscalar,hz'] at h
  exact smul_ne_zero hslope hr h.symm

theorem circleParam_eq_implies_integer {u v : ℝ} (h : circleParam u = circleParam v) :
    ∃ k : ℤ, v = u+k := by
  have hh : v - u ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    (QuotientAddGroup.eq_iff_sub_mem (N := AddSubgroup.zmultiples (1 : ℝ))).mp h.symm
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  have hk' : (k : ℝ) = v - u := by simpa only [zsmul_eq_mul,mul_one] using hk
  exact ⟨k,by linarith⟩

end Poincare4D.H1.Handle.I3NativePeriodic

namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

theorem nativeCurve_germ {u : ℝ} (hu : u ∈ T.protectedOpen) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ (Subtype.val ∘ T.nativeCurve) u ∧
      mfderiv 𝓘(ℝ) nativeModel (Subtype.val ∘ T.nativeCurve) u 1 ≠ 0 := by
  obtain ⟨v,hv,hvu⟩ := hu
  let slope := (T.lastTime - T.firstTime)/T.ε
  have hne : slope ≠ 0 := (div_pos (sub_pos.mpr T.first_lt_last) T.ε_pos).ne'
  let tr : ℝ → ℝ := fun w => w + (v - u)
  have htr : Continuous tr := by fun_prop
  have htr₀ : tr u = v := by dsimp [tr]; ring
  have hfib (w : ℝ) : T.nativeCurve w = T.nativeCurve (tr w) :=
    periodicPath_circle_fiber _ (circleParam_translate hvu.symm w).symm
  rcases hv with hv | hv
  · have hV : IsOpen T.leftWindow := isOpen_Ioo
    let c := T.leftSigned (v-u)
    have hformula (w : ℝ) : T.leftSigned (tr w) = c+slope*w := by
      dsimp [c,slope,tr,leftSigned,forwardTime]
      have hε := T.ε_pos.ne'
      field_simp
      <;> ring
    have hmem : c+slope*u ∈ Ioo (-2) 2 := by
      rw [← hformula,htr₀]
      exact T.leftSigned_mem hv
    refine regular_affine_germ hne
      (T.left_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hmem)) (T.left_regular _ hmem) ?_
    have hh : tr ⁻¹' T.leftWindow ∈ 𝓝 u :=
      (hV.preimage htr).mem_nhds (show tr u ∈ T.leftWindow by rwa [htr₀])
    filter_upwards [hh] with w hw
    change (T.nativeCurve w).val = _
    rw [hfib w,T.nativeCurve_left (show tr w ∈ T.leftWindow from hw),hformula]
  · have hV : IsOpen T.rightWindow := isOpen_Ioo
    let c := T.rightSigned (v-u)
    have hformula (w : ℝ) : T.rightSigned (tr w) = c+slope*w := by
      dsimp [c,slope,tr,rightSigned,forwardTime]
      have hε := T.ε_pos.ne'
      field_simp
      <;> ring
    have hmem : c+slope*u ∈ Ioo (-2) 2 := by
      rw [← hformula,htr₀]
      exact T.rightSigned_mem hv
    refine regular_affine_germ hne
      (T.right_smooth.contMDiffAt (isOpen_Ioo.mem_nhds hmem)) (T.right_regular _ hmem) ?_
    have hh : tr ⁻¹' T.rightWindow ∈ 𝓝 u :=
      (hV.preimage htr).mem_nhds (show tr u ∈ T.rightWindow by rwa [htr₀])
    filter_upwards [hh] with w hw
    change (T.nativeCurve w).val = _
    rw [hfib w,T.nativeCurve_right (show tr w ∈ T.rightWindow from hw),hformula]

theorem nativeCurve_protected_smooth :
    let _ := physicalAtlas U
    ContMDiffOn 𝓘(ℝ) physicalModel ∞ T.nativeCurve T.protectedOpen :=
  physicalInterior_curve_smooth _ (fun _ hu => (T.nativeCurve_germ hu).1.contMDiffWithinAt)

theorem nativeCurve_protected_regular :
    let _ := physicalAtlas U
    ∀ u ∈ T.protectedOpen, mfderiv 𝓘(ℝ) physicalModel T.nativeCurve u 1 ≠ 0 := by
  let _ := physicalAtlas U
  change ∀ u ∈ T.protectedOpen, mfderiv 𝓘(ℝ) physicalModel T.nativeCurve u 1 ≠ 0
  intro u hu
  exact physicalInterior_curve_regular _ T.protectedOpen_isOpen
    (fun _ hv => (T.nativeCurve_germ hv).1.contMDiffWithinAt) hu (T.nativeCurve_germ hu).2

theorem nativeCurve_protected_inj (u v : ℝ) (hu : u ∈ T.protectedOpen) (hv : v ∈ T.protectedOpen)
    (he : T.nativeCurve u = T.nativeCurve v) : ∃ k : ℤ, v = u+k := by
  obtain ⟨u₀,hu₀,huₑ⟩ := hu
  obtain ⟨v₀,hv₀,hvₑ⟩ := hv
  have h₀ : (T.nativeCurve u₀).val = (T.nativeCurve v₀).val :=
    congrArg Subtype.val ((periodicPath_circle_fiber T.nativeLoop huₑ).trans
      (he.trans (periodicPath_circle_fiber T.nativeLoop hvₑ).symm))
  suffices h : u₀ = v₀ by
    apply circleParam_eq_implies_integer
    exact huₑ.symm.trans ((congrArg circleParam h).trans hvₑ)
  rcases hu₀ with hu₀ | hu₀ <;> rcases hv₀ with hv₀ | hv₀
  · rw [T.nativeCurve_left hu₀,T.nativeCurve_left hv₀] at h₀
    have h := T.left_inj (T.leftSigned_mem hu₀) (T.leftSigned_mem hv₀) h₀
    apply T.forwardTime_mono.injective
    exact (div_left_inj' (mul_ne_zero (by norm_num) T.ε_pos.ne')).mp h
  · exact False.elim ((Set.disjoint_left.mp T.supports_disjoint)
      (T.nativeCurve_left_support hu₀) (h₀.symm ▸ T.nativeCurve_right_support hv₀))
  · exact False.elim ((Set.disjoint_left.mp T.supports_disjoint)
      (T.nativeCurve_left_support hv₀) (h₀ ▸ T.nativeCurve_right_support hu₀))
  · rw [T.nativeCurve_right hu₀,T.nativeCurve_right hv₀] at h₀
    have h := T.right_inj (T.rightSigned_mem hu₀) (T.rightSigned_mem hv₀) h₀
    apply T.forwardTime_mono.injective
    have h' := (div_left_inj' (mul_ne_zero (by norm_num) T.ε_pos.ne')).mp (neg_inj.mp h)
    linarith

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
