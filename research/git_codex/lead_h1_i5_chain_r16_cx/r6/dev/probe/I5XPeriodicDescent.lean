import I5XCollarInteriorRank
import H1I3MarkedDiskCircleSource

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

/-- The exact circle quotient of a periodic read. -/
def circleOfPeriodic {M : Type} (g : ℝ → M) : CollarCircle → M :=
  AddCircle.liftIco 1 0 g

theorem circleOfPeriodic_coe {M : Type} {g : ℝ → M} (h : Periodic g 1) (t : ℝ) :
    circleOfPeriodic g (t : CollarCircle) = g t := by
  change g ((AddCircle.equivIco (1 : ℝ) 0 (QuotientAddGroup.mk t)).val) = g t
  rw [AddCircle.coe_equivIco_mk_apply]
  simpa [Int.fract,sub_eq_add_neg] using h.int_mul (-⌊t⌋) t

theorem periodic_of_circle {M : Type} (f : CollarCircle → M) :
    Periodic (fun t : ℝ => f (t : CollarCircle)) 1 :=
  fun t => congrArg f (AddCircle.coe_add_period (p := (1 : ℝ)) t)

theorem circleOfPeriodic_left {M : Type} (f : CollarCircle → M) :
    circleOfPeriodic (fun t : ℝ => f (t : CollarCircle)) = f := by
  funext x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact circleOfPeriodic_coe (periodic_of_circle f) t

section Native

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem circleOfPeriodic_smooth {g : ℝ → W U} (hp : Periodic g 1)
    (hg : ContMDiff 𝓘(ℝ) nativeModel ∞ g) :
    ContMDiff 𝓘(ℝ) nativeModel ∞ (circleOfPeriodic g) := by
  apply AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective QuotientAddGroup.mk_surjective
  exact hg.congr (circleOfPeriodic_coe hp)

theorem circleOfPeriodic_derivative_injective {g : ℝ → W U}
    (hp : Periodic g 1) (hg : ContMDiff 𝓘(ℝ) nativeModel ∞ g)
    (hr : ∀ t, mfderiv 𝓘(ℝ) nativeModel g t 1 ≠ 0)
    (q : CollarCircle) :
    Injective (mfderiv 𝓘(ℝ) nativeModel (circleOfPeriodic g) q) := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
  have he : (fun s : ℝ => circleOfPeriodic g (s : CollarCircle)) = g :=
    funext (circleOfPeriodic_coe hp)
  have h := AddCircle.mfderiv_comp_coe
    ((circleOfPeriodic_smooth hp hg).mdifferentiableAt (by simp) (x := (t : CollarCircle)))
  change (mfderiv 𝓘(ℝ) nativeModel (fun s : ℝ => circleOfPeriodic g (s : CollarCircle)) t) 1 =
      (mfderiv 𝓘(ℝ) nativeModel (circleOfPeriodic g) (t : CollarCircle))
        (AddCircle.parameterTangent (t : CollarCircle)) at h
  rw [he] at h
  have h' : (mfderiv 𝓘(ℝ) nativeModel (circleOfPeriodic g) (t : CollarCircle))
      (AddCircle.parameterTangent (t : CollarCircle)) ≠ 0 :=
    fun h0 => hr t (h.trans h0)
  intro v w
  obtain ⟨a,rfl⟩ := AddCircle.exists_smul_parameterTangent (t : CollarCircle) v
  obtain ⟨b,rfl⟩ := AddCircle.exists_smul_parameterTangent (t : CollarCircle) w
  rw [map_smul,map_smul]
  intro e
  rw [(smul_left_injective ℝ h') e]

/-- Smooth ambient reads which land in the intrinsic interior lift to the
boundaryless chart used by the embedding engine. -/
theorem smooth_intrinsic_circle_read {g : ℝ → W U}
    (hg : ContMDiff 𝓘(ℝ) nativeModel ∞ g) (hI : ∀ t, g t ∈ interiorStratum U) :
    ∃ G : ℝ → I5CollarInterior U, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ G ∧
      ∀ t, (G t).val = g t := by
  let A := I5CollarInterior U
  let G (t : ℝ) : A := ⟨g t,by
    change g t ∈ nativeModel.interior (W U)
    rw [← I3Middle.physical_interior_native]
    exact hI t⟩
  have hG : ContMDiff 𝓘(ℝ) nativeModel ∞ G :=
    (ContMDiff.subtypeVal_comp_iff A G).mp hg
  have hGE : ContMDiff 𝓘(ℝ) 𝓘(ℝ,DGP.nativeCoords) ∞ G :=
    (contMDiff_id_interiorAtlas nativeModel ∞ (M := A)).comp hG
  refine ⟨G,?_,fun _ => rfl⟩
  exact (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right _).mpr hGE

end Native

end Poincare4D.H1.Handle.I5X
