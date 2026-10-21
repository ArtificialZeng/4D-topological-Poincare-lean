import NativePInnerAngularExit
import NativePRadialSign

/-! The genuine Claude pointwise supplier a1b98ab5 discharges H in the
actual compact-region consumer. The original frozen raw target is unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff
namespace Poincare4D.NativeRelativeCriticalSwap.PInnerAngularExit
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : TopologicalSpace.Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

/-- The public stronger raw terminal preserves the SAME rhoS cutoff and
angular-weight controls with its actual finite-exit witness. -/
theorem nativePInnerAngularExitWithControlsTarget_holds :
    nativePInnerAngularExitWithControlsTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePInnerAngularExit_with_controls_of_radialSign
    (PRadialSign.nativePRadialSignTarget_holds (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))

/-- Actual finite nonnegative exit from the same S's literal p-inner-angular
region, for any actual Flow of this same field. No H/sign/compactness/exit
certificate is retained as an additional premise. -/
theorem nativePInnerAngularExitTarget_holds :
    NativePInnerAngularExitTargets.nativePInnerAngularExitTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hAs,hsB,-,-,hexit⟩ := nativePInnerAngularExitWithControlsTarget_holds
    D F hg hp hq hε hchart hlt C K G Φ hΦ
  exact ⟨ρs,hAs,hsB,hexit⟩

#print axioms nativePInnerAngularExitWithControlsTarget_holds
#print axioms nativePInnerAngularExitTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PInnerAngularExit
