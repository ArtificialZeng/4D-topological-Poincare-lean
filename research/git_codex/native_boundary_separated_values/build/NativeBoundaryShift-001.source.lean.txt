import NativeBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctShift NativeDistinctFamily NativeBoundaryTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Reuse the sealed actual shift in the prescribed open/narrow-height
region. Only the finite real-value selection is strengthened. -/
theorem nativeFiniteForbiddenShiftTarget_holds :
    nativeFiniteForbiddenShiftTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ p O hO hpO F hF
  let B : Set ℝ := insert 0 ((fun t=>t-g p.val) '' F)
  have hB : B.Finite := (hF.image _).insert 0
  have hev := eventually_supported_shift D₀ p.val p.property O hO hpO (1/2) (by norm_num)
  have hsmall := eventually_abs_sub_lt (0:ℝ) (by norm_num : (0:ℝ)<1/4)
  obtain ⟨ε,⟨h,Dh,K,R⟩,havoid,hs⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      ((eventually_avoid_finite hB).and (hsmall.filter_mono nhdsWithin_le_nhds))).exists
  rw [sub_zero] at hs
  have hε : ε≠0 := fun he=>havoid (Or.inl he)
  have hpK : p.val∈K := by
    by_contra hn
    have he := R.outside hn
    rw [R.value] at he
    exact hε (by linarith)
  refine ⟨⟨ε,O,h,Dh,K,R,hpK⟩,R.subset,?_,?_⟩
  · change h p.val∈Ioo (g p.val-1/4) (g p.val+1/4)
    rw [R.value]
    obtain ⟨hl,hu⟩ := abs_lt.mp hs
    exact ⟨by linarith,by linarith⟩
  · change h p.val∉F
    intro hf
    exact havoid (Or.inr ⟨h p.val,hf,by rw [R.value];ring⟩)

/-- The actual ORIGINAL end-event set is finite in each bounded height
band. The existing all-strata supplier already proves this from original
proper/smooth/Morse data; no global finiteness of end events is assumed. -/
theorem endValues_finite_band (D₀ : OriginalMorseData U g f₀ f₁) (a b : ℝ) :
    (endValues f₀ f₁∩Icc a b).Finite := by
  have H := badValues_locally_finite U g f₀ f₁ D₀.proper D₀.finite
    D₀.bottom_smooth D₀.bottom_proper D₀.bottom_morse
    D₀.top_smooth D₀.top_proper D₀.top_morse a b
  apply H.subset
  rintro t ⟨ht,hband⟩
  refine ⟨?_,hband⟩
  rcases ht with ht | ht
  · exact Or.inl (Or.inr ht)
  · exact Or.inr ht

#print axioms nativeFiniteForbiddenShiftTarget_holds
#print axioms endValues_finite_band
end Poincare4D.NativeBoundaryShift
