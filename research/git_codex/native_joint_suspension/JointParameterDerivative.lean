import NativeSuspensionFields

/-! The actual parameter derivative of an arbitrary joint smooth function
on a native model with boundary. Smoothness is proved through the actual
tangent map, and the scalar time derivative is produced by chain rule. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeJointSuspension

open NativeComparisonTransport

variable {E B X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [TopologicalSpace X] [ChartedSpace B X]
  (I : ModelWithCorners ℝ E B)

def parameterDerivative (H : X×ℝ → ℝ) (z : X×ℝ) : ℝ :=
  mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) H z (0,1)

/-- A global constant-time direction in the actual product tangent bundle.
Only the parameter line is boundaryless. -/
theorem constant_time_direction_smooth [IsManifold I ∞ X] :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z : X×ℝ => (⟨z,(0,1)⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) _)) := by
  have hz : ContMDiff (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z : X×ℝ => (⟨z,((0 : TangentSpace I z.1),0)⟩ :
        TangentBundle (I.prod 𝓘(ℝ,ℝ)) _)) :=
    Bundle.contMDiff_zeroSection (IB:=I.prod 𝓘(ℝ,ℝ)) ℝ
      (TangentSpace (I.prod 𝓘(ℝ,ℝ)))
  convert! suspension_field_smooth I (fun _ => 0) hz
    (fun _ => 0) (fun _ => 1) contMDiff_const contMDiff_const using 1
  funext z
  simp only [zero_smul]
  rfl

/-- The genuine dtH is C∞ for arbitrary H, not merely for an affine
comparison. This follows by applying its tangent map to (0,1). -/
theorem parameterDerivative_smooth [IsManifold I ∞ X]
    (H : X×ℝ → ℝ)
    (hH : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H) :
    ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (parameterDerivative I H) := by
  have ht := (hH.contMDiff_tangentMap (m:=∞) (by simp)).comp
    (constant_time_direction_smooth I)
  intro z
  have h := ht z
  rw [Bundle.contMDiffAt_totalSpace] at h
  exact h.2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun y => by
      simp [tangentMap,parameterDerivative]
      rfl))

/-- The actual derivative with fixed original x is supplied, rather than
assumed as a named coefficient. Existing parameter_rate contains the native
fixed-x inclusion chain rule. -/
theorem parameterDerivative_hasDerivAt
    (H : X×ℝ → ℝ)
    (hH : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H) (z : X×ℝ) :
    HasDerivAt (fun t => H (z.1,t)) (parameterDerivative I H z) z.2 := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t => H (z.1,t)) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : DifferentiableAt ℝ (fun t => H (z.1,t)) z.2 :=
    (hs.contDiff.differentiable (by simp)).differentiableAt
  have he : parameterDerivative I H z = deriv (fun t => H (z.1,t)) z.2 :=
    parameter_rate I H hH z _ hd.hasDerivAt
  rw [he]
  exact hd.hasDerivAt

end Poincare4D.NativeJointSuspension

#print axioms Poincare4D.NativeJointSuspension.parameterDerivative_smooth
#print axioms Poincare4D.NativeJointSuspension.parameterDerivative_hasDerivAt
