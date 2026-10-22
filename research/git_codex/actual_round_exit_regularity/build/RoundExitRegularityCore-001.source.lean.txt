import RoundExitRegularityTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundExitRegularity
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualRoundMixedTransport ActualRoundLensSource
open ActualImmersionSelfPairs ActualRoundExitGerm
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Every actual unit-circle point is sent to the original lens frontier.
This uses the literal homeomorphism and its two-sided interior equivalence. -/
theorem source_sphere_frontier
    (h : (closedBall (0:ℂ) 1) ≃ₜ Lens)
    (hh : ∀ z, (h z).val = roundLensFormula z.val)
    (hi : ∀ z : closedBall (0:ℂ) 1,
      z.val ∈ ball (0:ℂ) 1 ↔ (h z).val ∈ interior lens)
    (α : ℂ → WholeWhitneyCollar.Plane)
    (he : EqOn α roundLensFormula (closedBall (0:ℂ) 1))
    (q : ℂ) (hq : q ∈ sphere (0:ℂ) 1) :
    roundToOriginal α q ∈ planeCoordinates ⁻¹' frontier lens := by
  have hqc : q ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall hq
  have hm := source_mem h hh α he q hqc
  refine ⟨subset_closure hm,?_⟩
  intro hin
  have hh_in : (h ⟨q,hqc⟩).val ∈ interior lens := by
    change planeCoordinates (planeCoordinates.symm (α q)) ∈ interior lens at hin
    simpa only [planeCoordinates.apply_symm_apply, he hqc, ←hh ⟨q,hqc⟩] using hin
  have hqb : q ∈ ball (0:ℂ) 1 := (hi ⟨q,hqc⟩).mpr hh_in
  exact (ne_of_lt hqb) hq

/-- The original disk's boundary cleanliness becomes uniqueness against the
WHOLE closed round disk, including interior parameters. -/
theorem round_boundary_unique {X : Type} (β : ℂ → X)
    (hclean : ∀ z ∈ planeCoordinates ⁻¹' frontier lens,
      ∀ y ∈ planeCoordinates ⁻¹' lens, β z = β y → z = y)
    (h : (closedBall (0:ℂ) 1) ≃ₜ Lens)
    (hh : ∀ z, (h z).val = roundLensFormula z.val)
    (hi : ∀ z : closedBall (0:ℂ) 1,
      z.val ∈ ball (0:ℂ) 1 ↔ (h z).val ∈ interior lens)
    (α : ℂ → WholeWhitneyCollar.Plane)
    (he : EqOn α roundLensFormula (closedBall (0:ℂ) 1))
    (q : ℂ) (hq : q ∈ sphere (0:ℂ) 1) :
    ∀ w ∈ closedBall (0:ℂ) 1,
      roundDiskMap β α w = roundDiskMap β α q → w = q := by
  intro w hw hv
  have hsame : roundToOriginal α q = roundToOriginal α w :=
    hclean _ (source_sphere_frontier h hh hi α he q hq)
      _ (source_mem h hh α he w hw) hv.symm
  exact (source_injective h hh α he (sphere_subset_closedBall hq) hw hsame).symm

/-- Whole-disk uniqueness excludes the actual first-coordinate self-pair set. -/
theorem not_mem_selfPair_projection_of_unique {X : Type} (δ : ℂ → X) (q : ℂ)
    (hu : ∀ w ∈ closedBall (0:ℂ) 1, δ w = δ q → w = q) :
    q ∉ Prod.fst '' selfPairs δ (closedBall (0:ℂ) 1) := by
  rintro ⟨p,hp,hpq⟩
  have hw : p.2 = q := hu p.2 hp.2.1
    (hp.2.2.2.symm.trans (congrArg δ hpq))
  exact hp.2.2.1 (hpq.trans hw.symm)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s} {A : TubeArcData O T Q S a b}
  {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- All noncorner boundary points of the SAME B and SAME source α are regular,
exception-free and have unique whole-closed-disk preimages. -/
theorem actual_round_boundary_regularity (B : ProtectedGenericDisk C F N)
    (α : ℂ → WholeWhitneyCollar.Plane)
    (hs : ContDiffOn ℝ ∞ α roundCornersᶜ)
    (he : EqOn α roundLensFormula (closedBall (0:ℂ) 1))
    (hr : ∀ z ∈ closedBall (0:ℂ) 1, z ∉ roundCorners → Injective (fderiv ℝ α z))
    (q : ℂ) (hq : q ∈ sphere (0:ℂ) 1) (hcorner : q ∉ roundCorners) :
    q ∉ roundExceptionSet (roundDiskMap B.beta α) ∧
    Injective (mfderiv IPlane JFour (roundDiskMap B.beta α) q) ∧
    ∀ w ∈ closedBall (0:ℂ) 1,
      roundDiskMap B.beta α w = roundDiskMap B.beta α q → w = q := by
  obtain ⟨_,h,hh,hi⟩ := roundLensHomeomorphTarget_holds
  have hqc : q ∈ closedBall (0:ℂ) 1 := sphere_subset_closedBall hq
  have hu := round_boundary_unique B.beta B.boundary_clean h hh hi α he q hq
  refine ⟨?_,?_,hu⟩
  · intro hex
    rcases hex with hc | hp
    · exact hcorner hc
    · exact not_mem_selfPair_projection_of_unique (roundDiskMap B.beta α) q hu hp
  · rw [round_disk_derivative B.beta B.smooth α hs q hcorner]
    exact (B.rank _ (source_mem h hh α he q hqc)).comp
      (round_source_rank α hs q hcorner (hr q hqc hcorner))

end Poincare4D.ActualRoundExitRegularity
