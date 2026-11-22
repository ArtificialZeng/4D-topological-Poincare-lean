import I5XCircleRadialPhase
import I5XCollarPeriodicSlice

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport IndexOnePartner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure I5PeriodicEmbeddedRead {X : Set (W U)} (N : NeatFrontier U X) (B : Set (W U)) where
  read : ℝ → I5CollarInterior U
  smooth : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ read
  period : Periodic read 1
  level : ∀ t, N.ρ (read t).val = N.c
  band : ∀ t, (read t).val ∈ B
  embedded : isEmbeddedSlice i5CollarInteriorModel (fun t _ => read t) 0

def frontierPeriodicRead {X : Set (W U)} (N : NeatFrontier U X)
    (g : ℝ → W U) (hP : Periodic g 1) (hS : ContMDiff 𝓘(ℝ) nativeModel ∞ g)
    (hL : ∀ t, N.ρ (g t) = N.c) : C(CollarCircle,frontier X) := by
  have hF (q : CollarCircle) : circleOfPeriodic g q ∈ frontier X := by
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective q
    change (t : CollarCircle) = q at ht
    rw [← ht,circleOfPeriodic_coe hP,neat_frontier_eq N]
    exact hL t
  exact ⟨fun q => ⟨circleOfPeriodic g q,hF q⟩,
    (circleOfPeriodic_smooth hP hS).continuous.subtype_mk hF⟩

theorem frontierPeriodicRead_coe {X : Set (W U)} (N : NeatFrontier U X)
    {g : ℝ → W U} (hP : Periodic g 1) (hS : ContMDiff 𝓘(ℝ) nativeModel ∞ g)
    (hL : ∀ t, N.ρ (g t) = N.c) (t : ℝ) :
    (frontierPeriodicRead N g hP hS hL (t : CollarCircle)).val = g t :=
  circleOfPeriodic_coe hP t

private theorem intrinsic_derivative_nonzero {g : ℝ → I5CollarInterior U}
    (hg : ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ g)
    (hreg : ∀ t, mfderiv 𝓘(ℝ) i5CollarInteriorModel g t 1 ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ) nativeModel (Subtype.val ∘ g) t 1 ≠ 0 := by
  intro hz
  apply hreg t
  have hcomp := mfderiv_comp t
    (i5CollarInterior_val_smooth.mdifferentiableAt (by simp) (x := g t))
    (hg.mdifferentiableAt (by simp) (x := t))
  apply i5CollarInterior_val_rank (g t)
  have he := congrArg (fun L : ℝ →L[ℝ] DGP.nativeCoords => L 1) hcomp
  change _ = (mfderiv i5CollarInteriorModel nativeModel Subtype.val (g t))
    (mfderiv 𝓘(ℝ) i5CollarInteriorModel g t 1) at he
  rw [map_zero]
  exact he.symm.trans hz

private theorem circleOfPeriodic_injective {M : Type} {g : ℝ → M}
    (hp : Periodic g 1) (h : ∀ t u, g t = g u → ∃ k : ℤ, u = t + k) :
    Injective (circleOfPeriodic g) := by
  intro q r he
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective r
  rw [circleOfPeriodic_coe hp,circleOfPeriodic_coe hp] at he
  obtain ⟨k,rfl⟩ := h t u he
  exact (by simpa using ((periodic_of_circle (id : CollarCircle → CollarCircle)).int_mul k t).symm)

def I5PeriodicEmbeddedRead.germ {X B : Set (W U)} {N : NeatFrontier U X}
    (G : I5PeriodicEmbeddedRead N B) : I5RegularCircleGerm X B := by
  let g : ℝ → W U := Subtype.val ∘ G.read
  have hS : ContMDiff 𝓘(ℝ) nativeModel ∞ g := i5CollarInterior_val_smooth.comp G.smooth
  have hP : Periodic g 1 := G.period.comp Subtype.val
  have hc := circleOfPeriodic_smooth hP hS
  have hBand (q : CollarCircle) : circleOfPeriodic g q ∈ B ∩ interiorStratum U := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [circleOfPeriodic_coe hP]
    refine ⟨G.band t,?_⟩
    rw [I3Middle.physical_interior_native]
    exact (G.read t).property
  have hLev (q : CollarCircle) : circleOfPeriodic g q ∈ frontier X := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [circleOfPeriodic_coe hP,neat_frontier_eq N]
    exact G.level t
  have hi : Injective (circleOfPeriodic g) :=
    circleOfPeriodic_injective hP (fun t u he => G.embedded.2 t u (Subtype.ext he))
  let m := circleOfPeriodic g ∘ circleRadialPhase
  refine {
    read := m
    smooth := hc.comp_contMDiffOn circleRadialPhase_smooth
    inside := fun z _ => hBand (circleRadialPhase z)
    on_level := fun z _ => hLev (circleRadialPhase z)
    injOn := ?_
    tangent := ?_ }
  · intro z hz w hw he
    have he' := hi he
    rw [circleRadialPhase_on_sphere (⟨z,hz⟩ : CollarSphere),
      circleRadialPhase_on_sphere (⟨w,hw⟩ : CollarSphere)] at he'
    exact congrArg Subtype.val (collarCircleToSphere.symm.injective he')
  · intro z hz v hv hzv
    have hOpen : IsOpen (({0} : Set (Disk 2))ᶜ) := isClosed_singleton.isOpen_compl
    have hpz : z ∈ ({0} : Set (Disk 2))ᶜ := by
      intro he
      have hn := mem_sphere_zero_iff_norm.mp hz
      simp [mem_singleton_iff.mp he] at hn
    have hD := mfderiv_comp z
      (hc.mdifferentiableAt (by simp) (x := circleRadialPhase z))
      (((circleRadialPhase_smooth _ hpz).contMDiffAt (hOpen.mem_nhds hpz)).mdifferentiableAt (by simp))
    have h := congrArg (fun L : Disk 2 →L[ℝ] DGP.nativeCoords => L v) hD
    have hr := circleOfPeriodic_derivative_injective hP hS
      (intrinsic_derivative_nonzero G.smooth G.embedded.1) (circleRadialPhase z)
    apply circleRadialPhase_tangent_injective hz hv
    apply hr
    rw [map_zero]
    exact h.symm.trans hzv

theorem I5PeriodicEmbeddedRead.germ_coe {X B : Set (W U)} {N : NeatFrontier U X}
    (G : I5PeriodicEmbeddedRead N B) (t : ℝ) :
    (G.germ.frontierRead (t : CollarCircle)).val = (G.read t).val := by
  change circleOfPeriodic (Subtype.val ∘ G.read) (circleRadialPhase
    (collarCircleToSphere (t : CollarCircle)).val) = (G.read t).val
  rw [circleRadialPhase_on_sphere,collarCircleToSphere.symm_apply_apply,circleOfPeriodic_coe (G.period.comp Subtype.val)]
  rfl

theorem I5PeriodicEmbeddedRead.germ_image {X B : Set (W U)} {N : NeatFrontier U X}
    (G : I5PeriodicEmbeddedRead N B) :
    G.germ.read '' sphere 0 1 = range (Subtype.val ∘ G.read) := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (collarCircleToSphere.symm ⟨z,hz⟩)
    refine ⟨t,?_⟩
    have he := G.germ_coe t
    change (t : CollarCircle) = _ at ht
    rw [ht] at he
    have hh := collarCircleToSphere.apply_symm_apply (⟨z,hz⟩ : CollarSphere)
    change G.germ.read (collarCircleToSphere (collarCircleToSphere.symm ⟨z,hz⟩)).val =
      (G.read t).val at he
    rw [hh] at he
    exact he.symm
  · rintro ⟨t,rfl⟩
    exact ⟨(collarCircleToSphere (t : CollarCircle)).val,
      (collarCircleToSphere (t : CollarCircle)).property,G.germ_coe t⟩

end Poincare4D.H1.Handle.I5X
