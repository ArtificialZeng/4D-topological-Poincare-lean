import BoundaryExtensionTarget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWhitneyBoundaryExtension
open ActualWhitneyBoundaryFraming ActualWhitneyCircle ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

omit [T2Space X] in
/-- A globally defined linear trivialization detects zero in each actual fibre.
This uses its algebraic fibre inverse, not an assumed FiberBundle instance. -/
theorem coordinate_nonzero {d : ℂ → X} {K : Set ℂ}
    (e : Trivialization ℂ (π ℂ (NormalFiber d K)))
    (he : e.baseSet=univ) [e.IsLinear ℝ] (z : K) (v : NormalFiber d K z)
    (hv : v≠0) : (e ⟨z,v⟩).2 ≠0 := by
  have hz : z∈e.baseSet := by rw [he]; trivial
  rw [←e.linearEquivAt_apply (R:=ℝ) z hz v]
  exact fun h => hv ((e.linearEquivAt ℝ z hz).injective (h.trans (map_zero _).symm))

omit [T2Space X] in
theorem section_coordinates_continuous {d : ℂ → X} {K : Set ℂ}
    (e : Trivialization ℂ (π ℂ (NormalFiber d K))) (he : e.baseSet=univ)
    (τ : ∀z : K, NormalFiber d K z)
    (hτ : Continuous (fun z : K => (⟨z,τ z⟩ : NormalTotal d K))) :
    Continuous (fun z : K => (e ⟨z,τ z⟩).2) := by
  exact (e.continuousOn.comp_continuous hτ (fun z => e.mem_source.mpr (by rw [he]; trivial))).snd

omit [T2Space X] in
theorem boundaryExtensionObstructionTarget_holds : boundaryExtensionObstructionTarget (X:=X) := by
  intro d K E e he hl σ
  letI := hl
  have hz (z : K) : z∈e.baseSet := by rw [he]; trivial
  have hc : Continuous (fun u : Circle => (e ⟨boundaryBase E u,σ.value u⟩).2) :=
    (e.continuousOn.comp_continuous σ.continuous_value (fun u =>
      e.mem_source.mpr (hz _))).snd
  let c : C(Circle,{z : ℂ // z≠0}) :=
    ⟨fun u => ⟨(e ⟨boundaryBase E u,σ.value u⟩).2, coordinate_nonzero e he _ _ (σ.nonzero u)⟩,
      hc.subtype_mk _⟩
  have hcvalue (u : Circle) : (c u).val=(e ⟨boundaryBase E u,σ.value u⟩).2 := rfl
  constructor
  · rintro ⟨τ,hτ,hτnz,hτb⟩
    have hucont : Continuous (fun w : ClosedDisk => (e ⟨E.symm w,τ (E.symm w)⟩).2) :=
      (section_coordinates_continuous e he τ hτ).comp E.symm.continuous
    let u : C(ClosedDisk,{z : ℂ // z≠0}) :=
      ⟨fun w => ⟨(e ⟨E.symm w,τ (E.symm w)⟩).2,
        coordinate_nonzero e he _ _ (hτnz _)⟩,hucont.subtype_mk _⟩
    have hue : u.comp (ContinuousMap.inclusion sphere_subset_closedBall)=c := by
      ext w
      change (e ⟨boundaryBase E w,τ (boundaryBase E w)⟩).2=(e ⟨boundaryBase E w,σ.value w⟩).2
      exact congrArg (fun v : DiskNormalQuotient d (boundaryBase E w) =>
        (e ⟨boundaryBase E w,v⟩).2) (hτb w)
    exact ⟨c,hcvalue,nullhomotopic_of_exists_continuous_closedBall (by norm_num) ⟨u,hue⟩⟩
  · rintro ⟨c',hc',hnull⟩
    obtain ⟨u,hu⟩ := exists_continuous_closedBall_of_nullhomotopic hnull
    let τ : ∀z : K, NormalFiber d K z :=
      fun z => (e.linearEquivAt ℝ z (hz z)).symm ((u (E z)).val)
    have hτcoord (z : K) : (e ⟨z,τ z⟩).2=(u (E z)).val := by
      rw [←e.linearEquivAt_apply (R:=ℝ) z (hz z) (τ z)]
      exact (e.linearEquivAt ℝ z (hz z)).apply_symm_apply _
    have hτcont : Continuous (fun z : K => (⟨z,τ z⟩ : NormalTotal d K)) := by
      have huE : Continuous (fun z : K => (z,(u (E z)).val)) :=
        continuous_id.prodMk (continuous_subtype_val.comp (u.continuous.comp E.continuous))
      have hi := e.continuousOn_symm.comp_continuous huE (fun z =>
        ⟨hz z,mem_univ _⟩)
      apply hi.congr
      intro z
      change (⟨z,e.symm z ((u (E z)).val)⟩ : NormalTotal d K)=
        ⟨z,(e.linearEquivAt ℝ z (hz z)).symm ((u (E z)).val)⟩
      rw [e.linearEquivAt_symm_apply (R:=ℝ)]
    refine ⟨τ,hτcont,?_,?_⟩
    · intro z hzero
      have h := hτcoord z
      rw [hzero,←e.linearEquivAt_apply (R:=ℝ) z (hz z) 0,map_zero] at h
      exact (u (E z)).property h.symm
    · intro w
      apply (e.linearEquivAt ℝ (boundaryBase E w) (hz _)).injective
      rw [e.linearEquivAt_apply,e.linearEquivAt_apply,hτcoord]
      have hE : E (boundaryBase E w)=⟨w.val,sphere_subset_closedBall w.property⟩ := E.apply_symm_apply _
      rw [hE]
      have hw := congrArg (fun f : C(Circle,{z : ℂ // z≠0}) => (f w).val) hu
      change (u ⟨w.val,sphere_subset_closedBall w.property⟩).val=(c' w).val at hw
      exact hw.trans (hc' w)

end Poincare4D.ActualWhitneyBoundaryExtension
#print axioms Poincare4D.ActualWhitneyBoundaryExtension.boundaryExtensionObstructionTarget_holds
