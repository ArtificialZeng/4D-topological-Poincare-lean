import SmoothLevelTransportLaws
import ActualNativeRegularGap

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularLevelSmoothTransport
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary CountableMorseSupplier DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
  (R : RegularBand U g a b)

/-- Genuine produced simultaneous smooth level equivalences. The original
field and its same actual flow are retained, making the cocycle literal. -/
structure SmoothTransportFamily where
  dynamics : SmoothRegularFlow U g a b
  maps : ∀s (hs : s∈Icc a b) t (ht : t∈Icc a b),
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    FullLevel U g s ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ FullLevel U g t
  apply_flow : ∀s hs t ht (x : FullLevel U g s),
    (maps s hs t ht x).val=dynamics.flow x.val (s-t)
  inverse_flow : ∀s hs t ht (x : FullLevel U g t),
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    ((maps s hs t ht).symm x).val=dynamics.flow x.val (t-s)
  ends : ∀s hs t ht (x : FullLevel U g s),
    ((maps s hs t ht x).val∈range (bottom (U:Set P)) ↔
      x.val∈range (bottom (U:Set P))) ∧
    ((maps s hs t ht x).val∈range (top (U:Set P)) ↔
      x.val∈range (top (U:Set P)))
  cocycle : ∀r hr s hs t ht (x : FullLevel U g r),
    maps s hs t ht (maps r hr s hs x)=maps r hr t ht x
  self : ∀s hs (x : FullLevel U g s), maps s hs s hs x=x

variable {U g hg a b R}

/-- Actual construction from ONE genuinely smooth complete flow; this
intermediate is discharged internally by the original-data producer. -/
def transportFamilyOfFlow (B : SmoothRegularFlow U g a b) :
    SmoothTransportFamily U g hg a b R where
  dynamics := B
  maps := between R hg B
  apply_flow := between_apply_val R hg B
  inverse_flow := between_symm_apply_val R hg B
  ends := between_ends R hg B
  cocycle := between_comp R hg B
  self := between_self R hg B

/-- ORIGINAL-g terminal: actual compact smooth field and complete smooth
flow are produced internally, yielding genuine C∞ diffeomorphisms between
all literal original full levels in their canonical actual atlases. -/
theorem exists_actual_smooth_level_transport
    (hsub : ∀c : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤c}) :
    Nonempty (SmoothTransportFamily U g hg a b R) := by
  obtain ⟨B⟩ := exists_actual_smooth_regular_flow U g
    (fun x : P=>g (bottom (U:Set P) x)) (fun x : U=>g (top (U:Set P) x))
    hg hsub (fun _=>rfl) (fun _=>rfl) a b R.native R.bottom R.top
  exact ⟨transportFamilyOfFlow B⟩

variable {f₀ : P→ℝ} {f₁ : U→ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The literal original boundary restrictions, not auxiliary substitute
functions, inherit the given original common regular band. -/
theorem originalRegularBand (D : OriginalMorseData U g f₀ f₁)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    RegularBand U g a b := by
  refine ⟨hreg,?_,?_⟩
  · intro p hp
    have heq := ActualIsolatedCriticalValueGap.original_bottom_restriction_eq D
    rw [heq]
    exact hBreg p ((congrFun heq p) ▸ hp)
  · intro p hp
    have heq := ActualIsolatedCriticalValueGap.original_top_restriction_eq D
    rw [heq]
    exact hTreg p ((congrFun heq p) ▸ hp)

/-- Original Morse data supplies all geometry; no chosen flow, product,
diffeomorphism or hidden smoothness of a prior TOP collar is assumed. -/
theorem exists_original_morse_smooth_level_transport
    (D : OriginalMorseData U g f₀ f₁)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    Nonempty (SmoothTransportFamily U g D.smooth a b
      (originalRegularBand D hreg hBreg hTreg)) :=
  exists_actual_smooth_level_transport D.sublevels

end Poincare4D.RegularLevelSmoothTransport
