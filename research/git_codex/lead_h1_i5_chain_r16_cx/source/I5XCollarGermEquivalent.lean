import I5XCollarGermApproximation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem collarDirection_mem_control {z : Disk 2} (hz : z ∈ sphere (0 : Disk 2) 1) :
    z ∈ ({0} : Set (Disk 2))ᶜ := by
  intro h
  have he := mem_sphere_zero_iff_norm.mp hz
  simp [mem_singleton_iff.mp h] at he

/-- Restriction to the normalized radial germ preserves the trace and its
tangential jet, while keeping all punctured values in the control band. -/
def I5MarkedRegularCircle.toGerm {X B : Set (W U)} (C : I5MarkedRegularCircle X B) :
    I5RegularCircleGerm X B where
  read := C.circle.map ∘ collarDirection
  smooth := C.circle.smooth.comp_contMDiffOn collarDirection_smooth.contMDiffOn
  inside := by
    intro z hz
    exact ⟨C.circle.in_band (mem_image_of_mem _ (collarDirection_mem_sphere hz)),
      C.circle.in_interior (mem_image_of_mem _ (collarDirection_mem_sphere hz))⟩
  on_level := by
    intro z hz
    exact C.circle.in_frontier
      (mem_image_of_mem _ (collarDirection_mem_sphere (collarDirection_mem_control hz)))
  injOn := C.circle.injOn.congr (by
    intro z hz
    change C.circle.map z = C.circle.map (collarDirection z)
    rw [collarDirection_eq_self hz])
  tangent := by
    intro z hz v hv hv0
    have hzNe : z ∈ ({0} : Set (Disk 2))ᶜ := collarDirection_mem_control hz
    have hOpen : IsOpen (({0} : Set (Disk 2))ᶜ) := isClosed_singleton.isOpen_compl
    have hD : MDifferentiableAt 𝓘(ℝ,Disk 2) 𝓘(ℝ,Disk 2) collarDirection z :=
      ((collarDirection_smooth _ hzNe).contDiffAt (hOpen.mem_nhds hzNe)).contMDiffAt.mdifferentiableAt
        (by simp)
    have hd := mfderiv_comp z (C.circle.smooth.mdifferentiableAt (by simp) (x := collarDirection z))
      hD
    rw [mfderiv_eq_fderiv] at hd
    have he := congrArg (fun L : Disk 2 →L[ℝ] DGP.nativeCoords => L v) hd
    change _ = mfderiv 𝓘(ℝ,Disk 2) nativeModel C.circle.map (collarDirection z)
      (fderiv ℝ collarDirection z v) at he
    rw [collarDirection_tangent_derivative hz hv,collarDirection_eq_self hz] at he
    exact C.tangent z hz v hv (he.symm.trans hv0)

theorem I5MarkedRegularCircle.toGerm_agrees {X B : Set (W U)} (C : I5MarkedRegularCircle X B) :
    EqOn C.toGerm.read C.circle.map (sphere 0 1) := by
  intro z hz
  change C.circle.map (collarDirection z) = C.circle.map z
  rw [collarDirection_eq_self hz]

theorem I5MarkedRegularCircle.toGerm_frontierRead {X B : Set (W U)}
    (C : I5MarkedRegularCircle X B) : C.toGerm.frontierRead = C.frontierRead := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  exact C.toGerm_agrees (collarCircleToSphere q).property

theorem i5InteriorCircleGermApproximation_iff_marked :
    I5InteriorCircleGermApproximationLeaf U ↔ I5InteriorMarkedCircleApproximationLeaf U := by
  refine ⟨i5InteriorMarkedCircleApproximation_of_germs,?_⟩
  intro h X N B hB k f hgen hi hnull
  obtain ⟨C,hC,hH⟩ := h X N B hB k f hgen hi hnull
  refine ⟨fun i => (C i).toGerm,?_,?_⟩
  · intro i j hij
    rw [image_congr (C i).toGerm_agrees,image_congr (C j).toGerm_agrees]
    exact hC hij
  · intro i
    rw [(C i).toGerm_frontierRead]
    exact hH i

end Poincare4D.H1.Handle.I5X
