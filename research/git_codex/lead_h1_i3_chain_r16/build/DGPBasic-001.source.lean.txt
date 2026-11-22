import DGPStatements
import I3CInteriorSiteChart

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
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem shell_uniqueDiffOn {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    UniqueDiffOn ℝ (shell E r) := by
  intro z hz
  have hzNorm : r ≤ ‖z‖ := hz.2
  have hzN : 0 < ‖z‖ := hr.trans_le hzNorm
  obtain ⟨ℓ,hℓ,hℓz⟩ := exists_dual_vector ℝ z hzN.ne'
  let K := closedBall (0 : E) 1 ∩ ℓ ⁻¹' Ici r
  have hKc : Convex ℝ K := (convex_closedBall _ _).inter
    ((convex_Ici r).linear_preimage ℓ.toLinearMap)
  have hzK : z ∈ K := ⟨hz.1,show r ≤ ℓ z from hℓz.symm ▸ hzNorm⟩
  have hKsub : K ⊆ shell E r := by
    intro w hw
    refine ⟨hw.1,?_⟩
    have h := ℓ.le_opNorm w
    rw [hℓ,one_mul] at h
    exact (show r ≤ ℓ w from hw.2).trans ((le_abs_self _).trans h)
  let a := (r+1)/2
  have har : r < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have ha : 0 < a := hr.trans har
  let w : E := (a / ‖z‖) • z
  have hw : ‖w‖ = a := by
    rw [show w = (a / ‖z‖) • z from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ha.le hzN.le),div_mul_cancel₀ _ hzN.ne']
  have hwℓ : ℓ w = a := by
    rw [show w = (a / ‖z‖) • z from rfl, map_smul, hℓz]
    exact div_mul_cancel₀ _ hzN.ne'
  let J := ball (0 : E) 1 ∩ ℓ ⁻¹' Ioi r
  have hJ : IsOpen J := isOpen_ball.inter (isOpen_Ioi.preimage ℓ.continuous)
  have hwJ : w ∈ J := ⟨mem_ball_zero_iff.mpr (hw ▸ ha₁),show r < ℓ w from hwℓ ▸ har⟩
  have hJI : J ⊆ interior K := interior_maximal
    (fun w hv => ⟨ball_subset_closedBall hv.1, show r ≤ ℓ w from (show r < ℓ w from hv.2).le⟩) hJ
  exact (uniqueDiffOn_convex hKc ⟨w,hJI hwJ⟩ z hzK).mono hKsub

theorem disk_uniqueMDiff : UniqueMDiffOn 𝓘(ℝ,E) (closedBall (0 : E) 1) :=
  (uniqueDiffOn_convex (convex_closedBall (0 : E) 1)
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩).uniqueMDiffOn

theorem interior_open : IsOpen (interiorStratum U) := by
  rw [I3Middle.physical_interior_native]
  exact nativeModel.isOpen_interior (n := ∞) (by simp)

theorem level_ne_on_coreSide {X : Set (W U)} (N : NeatFrontier U X) (mode : Mode)
    {x : W U} (hx : x ∈ coreSide X mode) : N.ρ x ≠ N.c := by
  intro hr
  have hFront : x ∈ frontier X := by rw [neat_frontier_eq N]; exact hr
  cases mode
  · exact hx ((neat_isClosed N).frontier_subset hFront)
  · exact hFront.2 hx

/-- Turn the one-sided read into the exact full-source read used by interior
sites. The same seed is retained on the exterior of the thinner shell. -/
theorem paste_exterior {X : Set (W U)} {N : NeatFrontier U X} {B V : Set (W U)}
    {Q : AdmittedDisk N B V E} (G : RelativeDiskResult Q)
    (hOutside : ContMDiffOn 𝓘(ℝ,E) nativeModel ∞ Q.seed {z | Q.r < ‖z‖}) :
    ∃ f : E → W U, ContMDiff 𝓘(ℝ,E) nativeModel ∞ f ∧
      EqOn f G.read (closedBall 0 1) ∧ EqOn f Q.seed {z | G.radius < ‖z‖} ∧
      (∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ,E) nativeModel f x)) ∧
      ∀ x ∈ closedBall 0 1, N.ρ (f x) = N.c → fderiv ℝ (N.ρ ∘ f) x ≠ 0 := by
  let f (z : E) := if ‖z‖ < 1 then G.read z else Q.seed z
  have hi : IsOpen {z : E | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have ho : IsOpen {z : E | G.radius < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hBox : EqOn f G.read (closedBall 0 1) := by
    intro z hz
    by_cases h : ‖z‖ < 1
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (G.exact_shell ⟨hz,G.radius_lt_one.le.trans (le_of_not_gt h)⟩).symm
  have hOut : EqOn f Q.seed {z | G.radius < ‖z‖} := by
    intro z hz
    by_cases h : ‖z‖ < 1
    · exact (ite_eq_left h).trans (G.exact_shell ⟨mem_closedBall_zero_iff.mpr h.le,(show G.radius < ‖z‖ from hz).le⟩)
    · exact ite_eq_right h
  have hf : ContMDiff 𝓘(ℝ,E) nativeModel ∞ f := by
    intro z
    by_cases h : ‖z‖ < 1
    · have hN : closedBall (0 : E) 1 ∈ 𝓝 z := mem_of_superset (hi.mem_nhds h)
        (fun w hw => mem_closedBall_zero_iff.mpr (LT.lt.le hw))
      exact ((G.smooth z (mem_closedBall_zero_iff.mpr h.le)).contMDiffAt hN).congr_of_eventuallyEq
        (eventuallyEq_of_mem hN hBox)
    · have h' : G.radius < ‖z‖ := G.radius_lt_one.trans_le (le_of_not_gt h)
      have hr : Q.r < ‖z‖ := G.thin.trans h'
      have hN := (isOpen_lt continuous_const continuous_norm :
        IsOpen {w : E | Q.r < ‖w‖}).mem_nhds hr
      exact ((hOutside z hr).contMDiffAt hN).congr_of_eventuallyEq
        (eventuallyEq_of_mem (ho.mem_nhds h') hOut)
  refine ⟨f,hf,hBox,hOut,?_,?_⟩
  · intro x hx
    have h := mfderivWithin_congr (I := 𝓘(ℝ,E)) (I' := nativeModel) hBox (hBox hx)
    rw [mfderivWithin_eq_mfderiv (disk_uniqueMDiff x hx) (hf.mdifferentiableAt (by simp))] at h
    rw [h]
    exact G.rank x hx
  · intro x hx hLevel
    have hEq : EqOn (N.ρ ∘ f) (N.ρ ∘ G.read) (closedBall 0 1) :=
      fun _ hx => congrArg N.ρ (hBox hx)
    have h := fderivWithin_congr (𝕜 := ℝ) hEq (hEq hx)
    have hd := (contMDiff_iff_contDiff.mp (N.smooth.comp hf)).differentiable (by simp)
    rw [fderivWithin_eq_fderiv (disk_uniqueMDiff.uniqueDiffOn x hx) (hd x)] at h
    rw [h]
    exact G.regular x hx ((congrArg N.ρ (hBox hx)).symm.trans hLevel)

end Poincare4D.H1.Handle.DGP
