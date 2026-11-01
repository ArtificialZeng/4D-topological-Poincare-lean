import UnitTorusAngularTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapTorusAngularExtension
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualWhitneyBoundaryFraming ActualUnitTotalTrivializationBridge

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Constant scalar action is continuous in the EXISTING coinduced normal
total space, proved through a genuine full-base linear trivialization. -/
lemma scaled_total_continuous {d : ℂ → X} {K : Set ℂ}
    (e : Trivialization ℂ (π ℂ (NormalFiber d K))) (he : e.baseSet=univ)
    (hl : e.IsLinear ℝ) {A : Type*} [TopologicalSpace A]
    (b : A → K) (hb : Continuous b) (tau : ∀ x : A,DiskNormalQuotient d (b x))
    (htau : Continuous (fun x : A=>(⟨b x,tau x⟩ : NormalTotal d K))) (s : ℝ) :
    Continuous (fun x : A=>(⟨b x,s • tau x⟩ : NormalTotal d K)) := by
  let := hl
  have hc := continuous_full_trivialization_snd_comp e he _ htau
  have hscont : Continuous (fun _ : A=>s) := continuous_const
  have hscaled : Continuous (fun x : A=>s • (e ⟨b x,tau x⟩).2) := by
    simpa only [Pi.smul_def'] using hscont.smul hc
  have hout : Continuous (fun x : A=>(b x,s • (e ⟨b x,tau x⟩).2)) := hb.prodMk hscaled
  have hi := e.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous hout
    (fun x=>e.mem_target.mpr (by rw [he];trivial))
  apply hi.congr
  intro x
  have hx : b x∈e.baseSet := by rw [he];trivial
  have hlin : (e ⟨b x,s • tau x⟩).2=s • (e ⟨b x,tau x⟩).2 := by
    rw [←e.linearEquivAt_apply (R:=ℝ) (b x) hx,
      ←e.linearEquivAt_apply (R:=ℝ) (b x) hx]
    exact map_smul (e.linearEquivAt ℝ (b x) hx) s (tau x)
  have hp : (b x,s • (e ⟨b x,tau x⟩).2)=e ⟨b x,s • tau x⟩ :=
    (congrArg (Prod.mk (b x)) hlin.symm).trans (e.mk_proj_snd' (x:=(⟨b x,s • tau x⟩ : NormalTotal d K)) hx)
  exact (congrArg e.toOpenPartialHomeomorph.symm hp).trans
    (e.toOpenPartialHomeomorph.left_inv (e.mem_source.mpr hx))

/-- A real constant nonzero multiple of an actual section, with genuine
native-total continuity and without a new topology or new full frame. -/
def scaledBoundarySection {d : ℂ → X} {K : Set ℂ}
    {E : K ≃ₜ ActualWhitneyCircle.ClosedDisk}
    (e : Trivialization ℂ (π ℂ (NormalFiber d K))) (he : e.baseSet=univ)
    (hl : e.IsLinear ℝ) (s : ℝ) (hs : s≠0) (sigma : ActualBoundarySection d K E) :
    ActualBoundarySection d K E where
  value := fun u=>s • sigma.value u
  continuous_value := by
    have hb : Continuous (boundaryBase E) :=
      E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact scaled_total_continuous e he hl (boundaryBase E) hb sigma.value sigma.continuous_value s
  nonzero := fun u=>smul_ne_zero hs (sigma.nonzero u)

lemma scaledBoundarySection_extension_iff {d : ℂ → X} {K : Set ℂ}
    {E : K ≃ₜ ActualWhitneyCircle.ClosedDisk}
    (e : Trivialization ℂ (π ℂ (NormalFiber d K))) (he : e.baseSet=univ)
    (hl : e.IsLinear ℝ) (s : ℝ) (hs : s≠0) (hss : s*s=1)
    (sigma : ActualBoundarySection d K E) :
    HasNonzeroExtension (scaledBoundarySection e he hl s hs sigma) ↔ HasNonzeroExtension sigma := by
  constructor
  · rintro ⟨tau,htau,hne,hb⟩
    refine ⟨fun z=>s • tau z,scaled_total_continuous e he hl id continuous_id tau htau s,
      fun z=>smul_ne_zero hs (hne z),?_⟩
    intro u
    change s • tau (boundaryBase E u)=sigma.value u
    rw [hb u]
    change s • (s • sigma.value u)=sigma.value u
    rw [smul_smul,hss,one_smul]
  · rintro ⟨tau,htau,hne,hb⟩
    refine ⟨fun z=>s • tau z,scaled_total_continuous e he hl id continuous_id tau htau s,
      fun z=>smul_ne_zero hs (hne z),?_⟩
    intro u
    exact congrArg (fun v : DiskNormalQuotient d (boundaryBase E u)=>s • v) (hb u)
end Poincare4D.ActualUnitCapTorusAngularExtension
#print axioms Poincare4D.ActualUnitCapTorusAngularExtension.scaledBoundarySection_extension_iff
