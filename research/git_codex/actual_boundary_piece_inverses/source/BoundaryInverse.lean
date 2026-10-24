import BoundaryInverseRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPieceInverses
open Set Filter Topology
open scoped ContDiff

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Promote the actual derivative, rather than choose an unrelated equivalence. -/
theorem smoothInverseAt_of_injective {f : E → F} {a : E}
    (hf : ContDiffAt ℝ ∞ f a)
    (hinj : Function.Injective (fderiv ℝ f a))
    (hrank : Module.finrank ℝ E = Module.finrank ℝ F) : SmoothInverseAt f a := by
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f a).toLinearMap hinj hrank).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] F) = fderiv ℝ f a := by ext x; rfl
  have hd : HasFDerivAt f (L : E →L[ℝ] F) a := by
    rw [hL]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  refine ⟨e,rfl,hf.mem_toOpenPartialHomeomorph_source hd (by simp),?_⟩
  exact hf.to_localInverse hd (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A continuous transition on a closed piece is the smooth inverse composition
near the point, whenever its exact physical-coordinate identity holds there. -/
theorem relative_transition {f : E → F} {g : G → F} {T : G → E}
    {s : Set G} {a : G} (ha : a ∈ s) (hf : SmoothInverseAt f (T a))
    (hg : ContDiffAt ℝ ∞ g a) (hT : ContinuousWithinAt T s a)
    (heq : ∀ x ∈ s, f (T x) = g x) : ContDiffWithinAt ℝ ∞ T s a := by
  obtain ⟨e,hef,hea,heinv⟩ := hf
  have hinv : ContDiffAt ℝ ∞ e.symm (g a) := by rw [← heq a ha]; exact heinv
  have hcomp : ContDiffWithinAt ℝ ∞ (fun x => e.symm (g x)) s a :=
    (hinv.comp a hg).contDiffWithinAt
  have hnear : ∀ᶠ x in 𝓝[s] a, T x ∈ e.source :=
    hT (e.open_source.mem_nhds hea)
  apply hcomp.congr_of_eventuallyEq_of_mem _ ha
  filter_upwards [hnear,self_mem_nhdsWithin] with x hx hxs
  have hphys : e (T x) = g x := by rw [hef]; exact heq x hxs
  rw [← hphys,e.left_inv hx]

/-- Every whole original concave branch, outer-rim branch and outside sheet has
an actual local smooth inverse of its unchanged physical extension. -/
theorem boundaryPieceInverseTarget_holds : boundaryPieceInverseTarget := by
  refine ⟨?_,?_,?_⟩
  · intro c d b p hp
    apply smoothInverseAt_of_injective
      (ActualFiniteConcaveCollarPS.extension_contDiff c d b).contDiffAt
      (ActualFiniteConcaveCollarPS.extension_derivative_injective c d b p hp)
    norm_num [ActualFiniteConcaveCollarPS.E,Module.finrank_prod]
  · intro n c d b p hp
    apply smoothInverseAt_of_injective
      (ActualFiniteOuterCornerPS.extension_contDiff n c d b).contDiffAt
      (ActualFiniteOuterCornerPS.extension_derivative_injective n c d b p hp)
    norm_num [ActualFiniteOuterCornerPS.E,Module.finrank_prod]
  · intro n b c p
    apply smoothInverseAt_of_injective
      (ActualFiniteOutsideSheetPS.physical_contDiff n b c).contDiffAt
      (ActualFiniteOutsideSheetPS.physical_derivative_injective n b c p)
    norm_num [ActualFiniteOutsideSheetPS.E,Module.finrank_prod]

theorem relativeTransitionTarget_holds : relativeTransitionTarget := by
  intro f g T s a ha hf hg hT heq
  exact relative_transition ha hf hg hT heq

theorem exact_consumer : boundaryPieceInverseTarget ∧ relativeTransitionTarget :=
  exactRaw boundaryPieceInverseTarget_holds relativeTransitionTarget_holds

end Poincare4D.ActualBoundaryPieceInverses
