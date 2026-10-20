import ActualProtectedRegularTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualRegularTailPush
open ProperCobordism NativeComparisonTransport NativeFlow NativeBoundaryFlow
  NativeRegularSlabProduct ActualNativeRegularSlabProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- An actual instant push of the CLOSED original tail into its OPEN tail.
This is a deformation with positive-time range control, not a homeomorphism
between a manifold with boundary and its interior. -/
structure InstantTailPush (g : CappedCylinder (U:Set P) → ℝ) (a b : ℝ) where
  deformation : C(unitInterval × {x : CappedCylinder (U:Set P) // a ≤ g x},
    {x : CappedCylinder (U:Set P) // a ≤ g x})
  zero : ∀ x, deformation (0,x)=x
  height : ∀ s x, g (deformation (s,x)).val =
    g x.val - (s:ℝ) * min 0 (g x.val-b)
  positive : ∀ s : unitInterval, 0<(s:ℝ) → ∀ x, a<g (deformation (s,x)).val
  fixed_above : ∀ s x, b≤g x.val → deformation (s,x)=x
  bottom : ∀ s x, (deformation (s,x)).val∈range (ProperCobordism.bottom (U:Set P)) ↔
    x.val∈range (ProperCobordism.bottom (U:Set P))
  top : ∀ s x, (deformation (s,x)).val∈range (ProperCobordism.top (U:Set P)) ↔
    x.val∈range (ProperCobordism.top (U:Set P))

/-- The original all-strata regular data produce the actual complete field,
jointly continuous flow and instant tail push internally. No flow, collar,
desired map or target component certificate is assumed. -/
theorem exists_actual_regular_tail_push
    (g : CappedCylinder (U:Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
    (hbottom : ∀ x : P, g (ProperCobordism.bottom (U:Set P) x)=f₀ x)
    (htop : ∀ x : U, g (ProperCobordism.top (U:Set P) x)=f₁ x)
    (a b : ℝ) (hab : a<b)
    (hreg : ∀ x, g x∈Icc a b → ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x∈Icc a b → ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x∈Icc a b → ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (InstantTailPush U g a b) := by
  obtain ⟨V,hV,hcompact,hrate,hbounds,htangent,_⟩ :=
    exists_actual_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
      a b hreg hBreg hTreg
  have hfamily := exists_capped_complete_solution_family U V hV htangent hcompact
  obtain ⟨Φ,hzero,hcurve,_hadd,hcont,hends,_hstationary⟩ :=
    exists_continuous_native_complete_family U V hcompact hfamily
  let T := {x : CappedCylinder (U:Set P) // a≤g x}
  let τ : unitInterval → T → ℝ := fun s x => (s:ℝ)*min 0 (g x.val-b)
  have hvalue (s : unitInterval) (x : T) :
      g (Φ x.val (τ s x))=g x.val-τ s x := by
    by_cases hxb : g x.val≤b
    · have hmin : min 0 (g x.val-b)=g x.val-b := min_eq_right (sub_nonpos.mpr hxb)
      have ht : g x.val-τ s x∈Icc a b := by
        dsimp [τ]
        rw [hmin]
        have hs := s.property
        have hprod := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hxb)
        have hlower := mul_nonneg hs.1 (sub_nonneg.mpr hxb)
        constructor <;> nlinarith [x.property]
      have h := native_integralCurve_slab_rate g hg V hrate hbounds (hcurve x.val)
        (τ s x) (by simpa only [hzero] using (show g x.val∈Icc a b from ⟨x.property,hxb⟩))
        (by simpa only [hzero] using ht)
      simpa only [hzero] using h.1
    · have hz : τ s x=0 := by
        dsimp [τ]
        rw [min_eq_left (sub_nonneg.mpr (le_of_not_ge hxb)),mul_zero]
      rw [hz,hzero,sub_zero]
  have htail (s : unitInterval) (x : T) : a≤g (Φ x.val (τ s x)) := by
    rw [hvalue]
    have ht : τ s x≤0 := mul_nonpos_of_nonneg_of_nonpos s.property.1 (min_le_left _ _)
    linarith [x.property]
  let D : C(unitInterval × T,T) := {
    toFun := fun q => ⟨Φ q.2.val (τ q.1 q.2),htail q.1 q.2⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have hτ : Continuous (fun q : unitInterval × T => τ q.1 q.2) := by
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.min ((hg.continuous.comp
            (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
      exact hcont.comp (hτ.prodMk (continuous_subtype_val.comp continuous_snd)) }
  refine ⟨{
    deformation := D
    zero := ?_
    height := fun s x => hvalue s x
    positive := ?_
    fixed_above := ?_
    bottom := fun s x => (hends x.val (τ s x)).1
    top := fun s x => (hends x.val (τ s x)).2.1 }⟩
  · intro x
    apply Subtype.ext
    change Φ x.val ((0:ℝ)*min 0 (g x.val-b))=x.val
    rw [zero_mul,hzero]
  · intro s hs x
    change a<g (Φ x.val (τ s x))
    rw [hvalue]
    by_cases hxb : g x.val≤b
    · dsimp [τ]
      rw [min_eq_right (sub_nonpos.mpr hxb)]
      have hprod := mul_nonneg (sub_nonneg.mpr s.property.2)
        (sub_nonneg.mpr x.property)
      have hpos := mul_pos hs (sub_pos.mpr hab)
      nlinarith
    · have hz : τ s x=0 := by
        dsimp [τ]
        rw [min_eq_left (sub_nonneg.mpr (le_of_not_ge hxb)),mul_zero]
      rw [hz,sub_zero]
      exact hab.trans_le (le_of_not_ge hxb)
  · intro s x hx
    apply Subtype.ext
    change Φ x.val (τ s x)=x.val
    have hz : τ s x=0 := by
      dsimp [τ]
      rw [min_eq_left (sub_nonneg.mpr hx),mul_zero]
    rw [hz,hzero]

end Poincare4D.ActualRegularTailPush
