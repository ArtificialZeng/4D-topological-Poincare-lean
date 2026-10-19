import ActualRegularJointFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointGlobalRegularFamily
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The literal moving-level normalization for the actual sublevel transport. -/
def normalizedFamily (A : JointRoundings F c η)
    (z : CappedCylinder (U : Set P) × ℝ) : ℝ :=
  jointFunction A z-c+(A.b/4)*(1-2*z.2)

theorem normalizedFamily_smooth [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (normalizedFamily A) :=
  ((jointFunction_smooth A hg).sub contMDiff_const).add
    (contMDiff_const.mul (contMDiff_const.sub (contMDiff_const.mul contMDiff_snd)))

theorem normalizedFamily_one (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) : normalizedFamily A (x,1) = g x-c-A.b/4 := by
  unfold normalizedFamily
  rw [jointFunction_one]
  ring

/-- A genuine compact parameter-space strip for the subsequent complete flow.
This is not inferred merely from pointwise properness. -/
theorem normalizedFamily_compact_strip [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a}) :
    IsCompact {z : CappedCylinder (U : Set P) × ℝ |
      |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1} := by
  apply (jointFunction_joint_compact_sublevels A hg hsub (c+A.b/4+2*(A.b/200)) 0 1).of_isClosed_subset
  · exact (isClosed_le (normalizedFamily_smooth A hg).continuous.abs continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  · intro z hz
    refine ⟨?_,hz.2⟩
    have hupper := (abs_le.mp hz.1).2
    change jointFunction A z-c+(A.b/4)*(1-2*z.2) ≤ 2*(A.b/200) at hupper
    have hb := A.positive
    nlinarith [hz.2.2]

theorem normalizedFamily_slice_mfderiv [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (s : ℝ) (x : CappedCylinder (U : Set P)) :
    mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => normalizedFamily A (y,s)) x =
    mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => jointFunction A (y,s)) x := by
  have hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (fun y : CappedCylinder (U : Set P) => jointFunction A (y,s)) :=
    (jointFunction_smooth A hg).comp (contMDiff_id.prodMk contMDiff_const)
  have heq : (fun y : CappedCylinder (U : Set P) => normalizedFamily A (y,s)) =
      (fun y => jointFunction A (y,s)) +
        (fun _ => -c+(A.b/4)*(1-2*s)) := by
    funext y
    simp only [normalizedFamily,Pi.add_apply]
    ring
  rw [heq]
  erw [mfderiv_add (hf.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const,add_zero]

theorem normalizedFamily_noncritical_of_isolated_band [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c-a) (c+a) ⊆ Icc u v)
    (hisolated : ∀ x : CappedCylinder (U : Set P), g x ∈ Icc (c-a) (c+a) →
      IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x → g x=c)
    (hsmall : A.b/4+2*(A.b/200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : CappedCylinder (U : Set P))
    (hx : |normalizedFamily A (x,s)| ≤ 2*(A.b/200)) :
    ¬ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (fun y => normalizedFamily A (y,s)) x := by
  change mfderiv _ _ _ x ≠ 0
  rw [normalizedFamily_slice_mfderiv A hg s x]
  exact jointFunction_noncritical_of_isolated_band A ha hband hisolated hsmall s hs x hx

end Poincare4D.ActualJointGlobalRegularFamily

#print axioms Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_compact_strip
#print axioms Poincare4D.ActualJointGlobalRegularFamily.normalizedFamily_noncritical_of_isolated_band
