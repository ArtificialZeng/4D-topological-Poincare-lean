import H1I2Prelim
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Attempt 3: isolate relative embedded smoothing after the endpoint collars. -/
theorem arcSiteLeaf_holds : ArcSiteLeaf U := by
  intro X N A
  have hK : IsCompact ({A.source, A.target} : Set (W U)) :=
    (isCompact_singleton : IsCompact ({A.target} : Set (W U))).insert A.source
  have hlevels : {A.source, A.target} ⊆ {w | N.ρ w = N.c} := by
    intro w hw
    rcases hw with hw | hw
    · subst w; exact request_source_height N A
    · have hw' : w = A.target := by simpa using hw
      subst w; exact request_target_height N A
  obtain ⟨O, hO, hKO, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N _ hK hlevels
  have hsourceO : A.source ∈ O := hKO (by simp)
  have htargetO : A.target ∈ O := hKO (by simp)
  have hsource_flow := C.fflow_level A.source hsourceO
  have htarget_flow := C.fflow_level A.target htargetO
  have hcore : ∃ f : Disk 1 → W U,
      ContMDiff 𝓘(ℝ, Disk 1) nativeModel ∞ f ∧
      InjOn f (coreDom A.placement 1) ∧
      (∀ x ∈ coreDom A.placement 1,
        Injective (mfderiv 𝓘(ℝ, Disk 1) nativeModel f x)) ∧
      CoreStratum A.placement f ∧
      f '' attachArc A.placement 1 = {A.source, A.target} ∧
      f '' (coreDom A.placement 1 \ attachArc A.placement 1) ⊆ Xᶜ ∧
      (∀ x ∈ attachArc A.placement 1, Transverse .attach (N.ρ ∘ f) x) ∧
      f '' coreDom A.placement 1 ⊆ A.support := by
    exact?
  obtain ⟨f, hf, hinj, himm, hstr, hatt, hside, htrans, hsupp⟩ := hcore
  have hface : FaceTransverse A.placement f := by
    cases hp : A.placement with
    | interior => trivial
    | half s => trivial
    | mixed s => exact False.elim (A.not_mixed s hp)
  let S : HandleSiteR2 X N .attach := {
    k := 1, one_le := by omega, le_two := by omega,
    placement := A.placement, core := f, smooth := hf, injOn := hinj,
    immersion := himm, in_stratum := hstr,
    attaching := by
      rw [hatt]
      intro w hw
      rcases hw with hw | hw
      · subst w; exact A.source_frontier
      · have hw' : w = A.target := by simpa using hw
        subst w; exact A.target_frontier,
    side := hside, transverse := htrans, face_transverse := hface }
  exact ⟨S, rfl, rfl, hsupp, hatt⟩
end Poincare4D.H1.Handle.H1I2
