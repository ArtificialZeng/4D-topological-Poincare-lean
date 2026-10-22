import NativeBoundaryNumericTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryNumeric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeBoundaryTargets NativeBoundaryMain NativeBoundaryNumericTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g h : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Quantitative punctured gaps permit independent radius choices: each
radius is at most one quarter of the distance to every other native event. -/
theorem exists_numeric_windows (Dh : OriginalMorseData U h f₀ f₁)
    (hinj : InjOn h (criticalSet h)) (he : EndSeparated h h f₀ f₁) :
    Nonempty (NumericWindows h f₀ f₁) := by
  have H : ∀ p : criticalSet h,∃ δ : ℝ,IsolatedEventWindow h f₀ f₁ p.val δ ∧ δ≤1/4 ∧
      ∀ q,IsCriticalPointAt nativeModel h q→q≠p.val→4*δ≤|h q-h p.val| := by
    intro p
    have hh := he p.val p.property
    exact exists_strong_isolated_window Dh hinj p.val p.property hh.1 hh.2
  choose radius hw hb hs using H
  refine ⟨{radius:=radius,window:=hw,disjoint:=?_,locallyFinite:=?_}⟩
  · intro p q hpq
    have hqp : q.val≠p.val := fun he=>hpq (Subtype.ext he.symm)
    have hpq' : p.val≠q.val := fun he=>hpq (Subtype.ext he)
    have hv : h p.val≠h q.val := fun he=>hpq (Subtype.ext (hinj p.property q.property he))
    have h₁ := hs p q.val q.property hqp
    have h₂ := hs q p.val p.property hpq'
    apply Set.disjoint_left.mpr
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hv with hv | hv
    · rw [abs_of_pos (sub_pos.mpr hv)] at h₁
      rw [abs_of_neg (sub_neg.mpr hv)] at h₂
      linarith [ht₁.2,ht₂.1]
    · rw [abs_of_neg (sub_neg.mpr hv)] at h₁
      rw [abs_of_pos (sub_pos.mpr hv)] at h₂
      linarith [ht₁.1,ht₂.2]
  · intro c
    refine ⟨Iio (c+1),isOpen_Iio.mem_nhds (by simp),?_⟩
    apply (NativeDistinctCountable.critical_indices_finite_below Dh (c+2)).subset
    rintro p ⟨y,hy,hyo⟩
    have hy' : y<c+1 := hyo
    have hbound := (hw p).bound
    change h p.val≤c+2
    linarith [hy.1]

/-- TRUE optional raw consumer: actual disjoint, numerically locally finite
closed single-event windows, with all original data produced internally. -/
theorem nativeBoundaryNumericWindowsTarget_holds :
    nativeBoundaryNumericWindowsTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro _resident D₀
  obtain ⟨h,Dh,H,hs,hi,he⟩ := nativeBoundarySeparatedValuesTarget_holds D₀
  have hinj : InjOn h (criticalSet h) := by
    intro x hx y hy heq
    exact hi ((H.critical x).mp hx) ((H.critical y).mp hy) heq
  have hend : EndSeparated h h f₀ f₁ := fun p hp=>he p ((H.critical p).mp hp)
  exact ⟨h,Dh,H,hs,hi,he,exists_numeric_windows Dh hinj hend⟩

#print axioms nativeBoundaryNumericWindowsTarget_holds
end Poincare4D.NativeBoundaryNumeric
