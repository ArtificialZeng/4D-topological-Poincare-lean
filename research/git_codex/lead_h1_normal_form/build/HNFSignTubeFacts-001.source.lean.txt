import HNFSignCompact
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- The transverse model domain in the two inhabited placements. -/
def HNFnormalDomain (p : Placement) (k : ℕ) : Set (Disk (5-k)) :=
  match p with
  | .half _ => {z | 0 ≤ fc z}
  | _ => univ

theorem HNFnormalDomain_zero (p : Placement) (k : ℕ) : (0 : Disk (5-k)) ∈ HNFnormalDomain p k := by
  cases p <;> simp [HNFnormalDomain,fc]

theorem HNFsignRegion_model (p : Placement) (k : ℕ) (hp : ∀ s, p ≠ .mixed s) :
    HNFsignRegion (E := Disk k) (HNFnormalDomain p k) = modelRegion p k := by
  cases p with
  | interior => ext w; simp [HNFsignRegion,HNFnormalDomain,modelRegion,modelDomain]
  | half s => ext w; simp [HNFsignRegion,HNFnormalDomain,modelRegion,modelDomain,and_left_comm]
  | mixed s => exact (hp s rfl).elim

theorem HNFcoreDom_nonMixed (p : Placement) (k : ℕ) (hp : ∀ s, p ≠ .mixed s) :
    coreDom p k = closedBall 0 1 ∧ attachArc p k = sphere 0 1 := by
  cases p with
  | interior => exact ⟨rfl,rfl⟩
  | half s => exact ⟨rfl,rfl⟩
  | mixed s => exact (hp s rfl).elim

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Composition produces a scalar function smooth relative to the actual model region. -/
theorem HNFtube_scalar_smooth {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j) :
    ContDiffOn ℝ ∞ (N.ρ ∘ T.tube i) (modelRegion (S i).placement (S i).k) := by
  exact (N.smooth.comp_contMDiffOn (T.smooth i)).contDiffOn

/-- Full-region radial transversality is recovered from agreement on the entire unit core. -/
theorem HNFtube_radial_positive {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    {C : CollarData X N S O} (T : TubeData X N S O C) (i : Fin j)
    (θ : Disk (S i).k) (hθ : ‖θ‖ = 1) :
    0 < fderivWithin ℝ (N.ρ ∘ T.tube i) (modelRegion (S i).placement (S i).k) (θ,0) (θ,0) := by
  let R := modelRegion (S i).placement (S i).k
  let B := closedBall (0 : Disk (S i).k) 1
  let L : Disk (S i).k →L[ℝ] MS (S i).k :=
    ContinuousLinearMap.inl ℝ (Disk (S i).k) (Disk (5-(S i).k))
  have hnm : ∀ s, (S i).placement ≠ .mixed s := (S i).placement_ne_mixed
  obtain ⟨hcore,hatt⟩ := HNFcoreDom_nonMixed _ _ hnm
  have hreg := HNFsignRegion_model (S i).placement (S i).k hnm
  have hB : UniqueDiffOn ℝ B := HNFball_uniqueDiff (by norm_num)
  have hθB : θ ∈ B := by simp [B,hθ]
  have hmap : MapsTo L B R := by
    intro x hx
    have hx' : ‖x‖ ≤ 1 := by simpa [B] using hx
    change (x,0) ∈ modelRegion (S i).placement (S i).k
    rw [← hreg]
    exact ⟨by linarith,HNFnormalDomain_zero _ _,by simp⟩
  have hpos := HNFcore_radial T i θ (by rw [hatt]; simpa using hθ)
    (by rw [hcore]; exact hB θ hθB)
  rw [hcore] at hpos
  have hcomp := fderivWithin_comp θ
    ((HNFtube_scalar_smooth T i).differentiableOn (by simp) _ (hmap hθB))
    L.differentiableAt.differentiableWithinAt hmap (hB θ hθB)
  rw [fderivWithin_eq_fderiv (hB θ hθB) L.differentiableAt, L.hasFDerivAt.fderiv] at hcomp
  have he := congrArg (fun A => A θ) hcomp
  change fderivWithin ℝ (fun x => N.ρ (T.tube i (x,0))) B θ θ =
    fderivWithin ℝ (N.ρ ∘ T.tube i) R (θ,0) (θ,0) at he
  rw [← he]
  exact hpos
end Poincare4D.H1.Handle
