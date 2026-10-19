import ActualJointCorrections

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualThreeStratumJointPatch
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open FiniteJointCorrectionPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The actual finite sum over every interior, bottom and top critical point
at the original common critical value. Empty strata need no special case. -/
def jointFunction (A : JointRoundings F c η) (z : CappedCylinder (U : Set P) × ℝ) : ℝ :=
  let := indexFintype F c
  patch g (correction A) z

def allKernels (A : JointRoundings F c η) : Set (CappedCylinder (U : Set P)) :=
  ⋃ i : Index F c, kernel A i

theorem allKernels_isCompact (A : JointRoundings F c η) : IsCompact (allKernels A) := by
  let := indexFintype F c
  exact isCompact_iUnion (kernel_isCompact A)

theorem jointFunction_smooth [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (jointFunction A) := by
  let := indexFintype F c
  exact contMDiff_patch _ g (correction A) hg (correction_native_smooth A hg)

theorem jointFunction_one (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) : jointFunction A (x,1) = g x := by
  let := indexFintype F c
  exact patch_at_one g (correction A) (correction_one A) x

theorem jointFunction_off_allKernels (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (hx : x ∉ allKernels A) (s : ℝ) :
    jointFunction A (x,s) = g x := by
  let := indexFintype F c
  exact patch_eq_baseline_off_union g (correction A) (kernel A)
    (correction_off_kernel A) x hx s

theorem jointFunction_tsupport_subset [T2Space P] (A : JointRoundings F c η) :
    tsupport (fun z : CappedCylinder (U : Set P) × ℝ => jointFunction A z - g z.1) ⊆
      allKernels A ×ˢ (univ : Set ℝ) := by
  let := indexFintype F c
  exact patch_correction_tsupport_subset g (correction A) (kernel A)
    (fun i => (kernel_isCompact A i).isClosed) (correction_off_kernel A)

theorem jointFunction_correction_hasCompactSupport [T2Space P]
    (A : JointRoundings F c η) (s : ℝ) :
    HasCompactSupport (fun x : CappedCylinder (U : Set P) => jointFunction A (x,s) - g x) := by
  let := indexFintype F c
  exact patch_correction_hasCompactSupport g (correction A) (kernel A)
    (kernel_isCompact A) (correction_off_kernel A) s

/-- The original closed handle/half-handle, rather than a supplied support
disjointness hypothesis, determines a whole spatial neighborhood uniformly in s. -/
theorem jointFunction_eventually_selected_on_oldMap [T2Space P]
    (A : JointRoundings F c η) (i : Index F c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ range (oldMap F c i)) :
    ∀ᶠ y in 𝓝 x, ∀ s : ℝ, jointFunction A (y,s) = g y + correction A i (y,s) := by
  let := indexFintype F c
  apply patch_eventually_selected_uniform g (correction A) (kernel A)
    (fun j => (kernel_isCompact A j).isClosed) (correction_off_kernel A) i x
  intro j hji hxj
  exact (Set.disjoint_left.mp (oldMaps_separated F c hji.symm)) hx
    (kernel_subset_oldMap A j hxj)

theorem jointFunction_mfderiv_on_oldMap [T2Space P]
    (A : JointRoundings F c η) (i : Index F c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ range (oldMap F c i)) (s : ℝ) :
    mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => jointFunction A (y,s)) x =
    mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
      (fun y => g y + correction A i (y,s)) x := by
  have heq : (fun y => jointFunction A (y,s)) =ᶠ[𝓝 x]
      (fun y => g y + correction A i (y,s)) :=
    (jointFunction_eventually_selected_on_oldMap A i x hx).mono (fun _ h => h s)
  exact heq.mfderiv_eq

/-- Compact sublevels of the actual original baseline survive this explicit
finite correction. Properness of the new family is a conclusion, not an input. -/
theorem jointFunction_compact_sublevels [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (s a : ℝ) : IsCompact {x : CappedCylinder (U : Set P) | jointFunction A (x,s) ≤ a} := by
  have hcont : Continuous (fun x : CappedCylinder (U : Set P) => jointFunction A (x,s)) :=
    (jointFunction_smooth A hg).continuous.comp (continuous_id.prodMk continuous_const)
  apply ((allKernels_isCompact A).union (hsub a)).of_isClosed_subset
    (isClosed_le hcont continuous_const)
  intro x hx
  by_cases hk : x ∈ allKernels A
  · exact Or.inl hk
  · apply Or.inr
    change g x ≤ a
    change jointFunction A (x,s) ≤ a at hx
    rwa [jointFunction_off_allKernels A x hk s] at hx

/-- One compact set controls the ORIGINAL joint sublevels over every compact
parameter interval, with no bounded-parameter assumption in the definition. -/
theorem jointFunction_joint_compact_sublevels [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (a l r : ℝ) :
    IsCompact {z : CappedCylinder (U : Set P) × ℝ |
      jointFunction A z ≤ a ∧ z.2 ∈ Icc l r} := by
  apply (((allKernels_isCompact A).union (hsub a)).prod isCompact_Icc).of_isClosed_subset
  · exact (isClosed_le (jointFunction_smooth A hg).continuous continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  · intro z hz
    refine ⟨?_,hz.2⟩
    by_cases hk : z.1 ∈ allKernels A
    · exact Or.inl hk
    · apply Or.inr
      change g z.1 ≤ a
      have h := hz.1
      change jointFunction A (z.1,z.2) ≤ a at h
      rwa [jointFunction_off_allKernels A z.1 hk z.2] at h

end Poincare4D.ActualThreeStratumJointPatch
