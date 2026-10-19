import ProtectedScalarCutoff

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ProtectedRegularTransport
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs
open ActualNativeRegularSlabProducts

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)

/-- All native field conditions, together with the prescribed protected-cut support. -/
structure ProtectedField (g : CappedCylinder (U : Set P) → ℝ) (d a b : ℝ) where
  V : (x : CappedCylinder (U : Set P)) → TangentSpace nativeModel x
  smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (CappedCylinder (U : Set P))))
  compact : IsCompact (tsupport V)
  rate : ∀ x, g x ∈ Icc a b → NormedSpace.fromTangentSpace (g x)
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) = -1
  bounds : ∀ x, -1 ≤ NormedSpace.fromTangentSpace (g x)
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ∧
    NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) ≤ 0
  tangent : TangentToEnds U V
  nonzero : ∀ x, g x ∈ Icc a b → V x ≠ 0
  support : tsupport V ⊆ {x | d < g x}

/-- A genuine protected-cut field is constructed internally from the original data.
The intermediate cutoff is zero below (d+a)/2, so its CLOSED support avoids g≤d. -/
theorem exists_protected_native_regular_slab_field
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (d a b : ℝ) (hda : d<a)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x ∈ Icc a b → ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (ProtectedField U g d a b) := by
  obtain ⟨V₀,hV₀,hc₀,hr₀,hb₀,ht₀,hn₀⟩ :=
    exists_actual_native_regular_slab_field U g f₀ f₁ hg hsub hbottom htop
      a b hreg hBreg hTreg
  let χ : CappedCylinder (U : Set P) → ℝ := fun x => protectedCutoff d a (g x)
  let V : (x : CappedCylinder (U : Set P)) → TangentSpace nativeModel x :=
    fun x => χ x • V₀ x
  have hχ : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ χ :=
    (protectedCutoff_contDiff d a).contMDiff.comp hg
  have hs : tsupport V ⊆ tsupport V₀ := by
    apply closure_minimal ?_ (isClosed_tsupport V₀)
    intro x hx
    apply subset_closure
    intro hz
    apply hx
    change χ x • V₀ x=0
    exact smul_eq_zero.mpr (Or.inr hz)
  have he : tsupport V ⊆ {x | (d+a)/2 ≤ g x} := by
    apply closure_minimal ?_ (isClosed_le continuous_const hg.continuous)
    intro x hx
    by_contra hn
    have ht : g x ≤ (d+a)/2 := (lt_of_not_ge hn).le
    apply hx
    change χ x • V₀ x=0
    rw [show χ x=0 from protectedCutoff_zero d a (g x) hda ht,zero_smul]
  have hone (x) (hx : g x∈Icc a b) : χ x=1 :=
    protectedCutoff_one d a (g x) hda hx.1
  have hrate (x) : NormedSpace.fromTangentSpace (g x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) = χ x *
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V₀ x)) := by
    change NormedSpace.fromTangentSpace (g x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (χ x • V₀ x)) = _
    rw [map_smul,map_smul,smul_eq_mul]
  refine ⟨{
    V := V
    smooth := hχ.smul_section hV₀
    compact := hc₀.of_isClosed_subset (isClosed_tsupport V) hs
    rate := ?_
    bounds := ?_
    tangent := ?_
    nonzero := ?_
    support := ?_ }⟩
  · intro x hx
    rw [hrate,hone x hx,one_mul]
    exact hr₀ x hx
  · intro x
    rw [hrate]
    have hc := protectedCutoff_bounds d a (g x)
    have hb := hb₀ x
    change 0≤χ x ∧ χ x≤1 at hc
    constructor <;> nlinarith [mul_nonneg hc.1 (show 0≤
      -NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V₀ x)) by linarith),
      mul_nonneg (show 0≤1-χ x by linarith) (show 0≤1+
      NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V₀ x)) by linarith)]
  · intro x hx
    change NormedSpace.fromTangentSpace (BoundaryCompatibleSeed.height U x)
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (χ x • V₀ x))=0
    rw [map_smul,map_smul,ht₀ x hx,smul_zero]
  · intro x hx
    change χ x • V₀ x ≠ 0
    rw [hone x hx,one_smul]
    exact hn₀ x hx
  · intro x hx
    have hh : (d+a)/2 ≤ g x := he hx
    change d<g x
    linarith

end Poincare4D.ProtectedRegularTransport
