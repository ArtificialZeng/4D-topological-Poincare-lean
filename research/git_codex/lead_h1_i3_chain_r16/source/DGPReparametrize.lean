import DGPBasic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev unitDisk (E : Type) [NormedAddCommGroup E] : Set E := closedBall 0 1

theorem diskMap (e : A ≃ₗᵢ[ℝ] E) : MapsTo e (unitDisk A) (unitDisk E) := by
  intro z hz
  rw [mem_closedBall_zero_iff,e.norm_map]
  exact mem_closedBall_zero_iff.mp hz

theorem ballMap (e : A ≃ₗᵢ[ℝ] E) : MapsTo e (ball (0 : A) 1) (ball (0 : E) 1) := by
  intro z hz
  rw [mem_ball_zero_iff,e.norm_map]
  exact mem_ball_zero_iff.mp hz

theorem shellMap (e : A ≃ₗᵢ[ℝ] E) (r : ℝ) : MapsTo e (shell A r) (shell E r) :=
  fun z hz => ⟨diskMap e hz.1,by change r ≤ ‖e z‖; rw [e.norm_map]; exact hz.2⟩

theorem iso_smooth (e : A ≃ₗᵢ[ℝ] E) :
    ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ (e : A → E) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff

theorem iso_rank_comp (e : A ≃ₗᵢ[ℝ] E) {f : E → W U} {S : Set A} {T : Set E} {x : A}
    (hx : x ∈ S) (hS : UniqueMDiffWithinAt 𝓘(ℝ,A) S x) (hMap : MapsTo e S T)
    (hf : MDifferentiableWithinAt 𝓘(ℝ,E) nativeModel f T (e x))
    (hr : Injective (mfderivWithin 𝓘(ℝ,E) nativeModel f T (e x))) :
    Injective (mfderivWithin 𝓘(ℝ,A) nativeModel (f ∘ e) S x) := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : HasFDerivAt (e : A → E) L x := L.hasFDerivAt
  have he := hL.differentiableAt.mdifferentiableAt
  have h := mfderivWithin_comp x hf he.mdifferentiableWithinAt hMap hS
  have hF : @Eq (A →L[ℝ] E) (mfderivWithin 𝓘(ℝ,A) 𝓘(ℝ,E) e S x) L := by
    rw [mfderivWithin_eq_fderivWithin,hL.hasFDerivWithinAt.fderivWithin hS.uniqueDiffWithinAt]
    rfl
  rw [h,hF]
  exact hr.comp e.injective

theorem iso_regular_comp (e : A ≃ₗᵢ[ℝ] E) {f : E → ℝ} {S : Set A} {T : Set E} {x : A}
    (hS : UniqueDiffWithinAt ℝ S x) (hMap : MapsTo e S T)
    (hf : DifferentiableWithinAt ℝ f T (e x)) (hr : fderivWithin ℝ f T (e x) ≠ 0) :
    fderivWithin ℝ (f ∘ e) S x ≠ 0 := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : HasFDerivAt (e : A → E) L x := L.hasFDerivAt
  have h := (hf.hasFDerivWithinAt.comp x hL.hasFDerivWithinAt hMap).fderivWithin hS
  rw [h]
  intro hz
  apply hr
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  exact DFunLike.congr_fun hz z

/-- Transport input data to a linearly isometric disk model. -/
def AdmittedDisk.reparametrize {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    (Q : AdmittedDisk N B V E) (e : A ≃ₗᵢ[ℝ] E) : AdmittedDisk N B V A where
  seed := Q.seed ∘ e
  continuous := Q.continuous.comp e.continuous.continuousOn (diskMap e)
  band := Q.band.comp (diskMap e)
  moving := Q.moving.comp (ballMap e)
  r := Q.r
  r_pos := Q.r_pos
  r_lt_one := Q.r_lt_one
  collar_smooth := Q.collar_smooth.comp (iso_smooth e).contMDiffOn (shellMap e _)
  collar_inj := Q.collar_inj.comp e.injective.injOn (shellMap e _)
  collar_rank := by
    intro x hx
    have hS := shell_uniqueDiffOn Q.r_pos Q.r_lt_one x hx
    have hy := shellMap e Q.r hx
    exact iso_rank_comp e hx hS.uniqueMDiffWithinAt (shellMap e _)
      ((Q.collar_smooth _ hy).mdifferentiableWithinAt (by simp)) (Q.collar_rank _ hy)
  collar_regular := by
    intro x hx h
    have hy := shellMap e Q.r hx
    apply iso_regular_comp e (f := N.ρ ∘ Q.seed) (shell_uniqueDiffOn Q.r_pos Q.r_lt_one x hx) (shellMap e _)
    · exact (contMDiffWithinAt_iff_contDiffWithinAt.mp
        ((N.smooth.comp_contMDiffOn Q.collar_smooth) _ hy)).differentiableWithinAt (by simp)
    · exact Q.collar_regular _ hy h

/-- Transport an output disk and its continuous homotopy back to the
original disk model. -/
def RelativeDiskResult.undoReparametrize {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    {Q : AdmittedDisk N B V E} (e : A ≃ₗᵢ[ℝ] E)
    (G : RelativeDiskResult (Q.reparametrize e)) : RelativeDiskResult Q := by
  let J : C(DiskDomain E, DiskDomain A) :=
    ⟨fun z => ⟨e.symm z.val,diskMap e.symm z.property⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let T : C(unitInterval × DiskDomain E, unitInterval × DiskDomain A) :=
    ⟨fun p => (p.1,J p.2),continuous_fst.prodMk (J.continuous.comp continuous_snd)⟩
  refine ⟨G.read ∘ e.symm,G.smooth.comp (iso_smooth e.symm).contMDiffOn (diskMap e.symm),
    G.injOn.comp e.symm.injective.injOn (diskMap e.symm),?_,?_,G.radius,G.thin,G.radius_lt_one,
    ?_,G.phase.comp T,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hy := diskMap e.symm hx
    exact iso_rank_comp e.symm hx (disk_uniqueMDiff x hx) (diskMap e.symm)
      ((G.smooth _ hy).mdifferentiableWithinAt (by simp)) (G.rank _ hy)
  · intro x hx h
    have hy := diskMap e.symm hx
    apply iso_regular_comp e.symm (f := N.ρ ∘ G.read) (disk_uniqueMDiff.uniqueDiffOn x hx) (diskMap e.symm)
    · exact (contMDiffWithinAt_iff_contDiffWithinAt.mp
        ((N.smooth.comp_contMDiffOn G.smooth) _ hy)).differentiableWithinAt (by simp)
    · exact G.regular _ hy h
  · intro x hx
    exact (G.exact_shell (shellMap e.symm _ hx)).trans (congrArg Q.seed (e.apply_symm_apply x))
  · intro z
    exact (G.phase_zero (J z)).trans (congrArg Q.seed (e.apply_symm_apply z.val))
  · intro z
    exact G.phase_one (J z)
  · intro t z hz
    have h : G.radius ≤ ‖(J z).val‖ := by change G.radius ≤ ‖e.symm z.val‖; rwa [e.symm.norm_map]
    exact (G.phase_rel t (J z) h).trans (congrArg Q.seed (e.apply_symm_apply z.val))
  · intro z
    exact G.phase_band (T z)
  · intro t z hz
    exact G.phase_moving t (J z) (ballMap e.symm hz)

end Poincare4D.H1.Handle.DGP
