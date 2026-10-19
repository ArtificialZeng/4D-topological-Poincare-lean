import BoundaryTangentRightInverse

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundaryPreservingLevelFlow
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ActualJointRoundingContract ActualThreeStratumJointPatch
open ActualJointGlobalRegularFamily ActualGlobalBoundaryRegularity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Moving-level normalization changes the ORIGINAL bottom restriction only
by a spatial constant; no tangent-map identity is an input. -/
theorem normalizedFamily_bottom_mfderiv (A : JointRoundings F c η)
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g) (s : ℝ) (x : P) :
    mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun y : P => normalizedFamily A (bottom (U : Set P) y,s)) x =
    mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun y : P => jointFunction A (bottom (U : Set P) y,s)) x := by
  have hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞
      (fun y : P => jointFunction A (bottom (U : Set P) y,s)) :=
    (jointFunction_smooth A hg).comp ((bottom_smooth U).prodMk contMDiff_const)
  have heq : (fun y : P => normalizedFamily A (bottom (U : Set P) y,s)) =
      (fun y : P => jointFunction A (bottom (U : Set P) y,s)) +
        (fun _ => -c+(A.b/4)*(1-2*s)) := by
    funext y
    simp only [normalizedFamily,Pi.add_apply]
    ring
  rw [heq]
  erw [mfderiv_add (hf.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const,add_zero]

/-- The same spatial-constant identity on the ORIGINAL top base U. -/
theorem normalizedFamily_top_mfderiv (A : JointRoundings F c η)
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g) (s : ℝ) (x : U) :
    mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun y : U => normalizedFamily A (top (U : Set P) y,s)) x =
    mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
      (fun y : U => jointFunction A (top (U : Set P) y,s)) x := by
  have hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞
      (fun y : U => jointFunction A (top (U : Set P) y,s)) :=
    (jointFunction_smooth A hg).comp ((top_smooth U).prodMk contMDiff_const)
  have heq : (fun y : U => normalizedFamily A (top (U : Set P) y,s)) =
      (fun y : U => jointFunction A (top (U : Set P) y,s)) +
        (fun _ => -c+(A.b/4)*(1-2*s)) := by
    funext y
    simp only [normalizedFamily,Pi.add_apply]
    ring
  rw [heq]
  erw [mfderiv_add (hf.contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const,add_zero]

/-- At every original bottom point in the actual compact moving strip, the
same H_s has a native spatial right inverse tangent to physical height.
Regularity is obtained from the previously proved original A/F kernel and
off-kernel classification, rather than postulated for H_s. -/
theorem normalizedFamily_bottom_tangent_rightInverse (A : JointRoundings F c η)
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c-a) (c+a) ⊆ Icc u v)
    (hend : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (hisolated : ∀ x : P, f₀ x ∈ Icc (c-a) (c+a) →
      IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x → f₀ x=c)
    (hsmall : A.b/4+2*(A.b/200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : P)
    (hx : |normalizedFamily A (bottom (U : Set P) x,s)| ≤ 2*(A.b/200)) :
    ∃ R : ℝ →L[ℝ] TangentSpace Native (bottom (U : Set P) x),
      (by exact (mfderiv Native 𝓘(ℝ,ℝ)
        (fun y => normalizedFamily A (y,s)) (bottom (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ ∧
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U)
        (bottom (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) = 0 := by
  apply bottom_tangent_rightInverse U (fun y => normalizedFamily A (y,s))
    ((normalizedFamily_smooth A hg).comp (contMDiff_id.prodMk contMDiff_const)) x
  rw [normalizedFamily_bottom_mfderiv A hg s x]
  exact jointFunction_bottom_noncritical A ha hband hend hisolated hsmall s hs x hx

/-- At every original top point in the SAME actual moving strip, the native
right inverse is tangent to physical height. No new derivative certificate is
assumed, and the top remains the original open base U. -/
theorem normalizedFamily_top_tangent_rightInverse (A : JointRoundings F c η)
    (hg : ContMDiff Native 𝓘(ℝ,ℝ) ∞ g)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c-a) (c+a) ⊆ Icc u v)
    (hend : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (hisolated : ∀ x : U, f₁ x ∈ Icc (c-a) (c+a) →
      IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x → f₁ x=c)
    (hsmall : A.b/4+2*(A.b/200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : U)
    (hx : |normalizedFamily A (top (U : Set P) x,s)| ≤ 2*(A.b/200)) :
    ∃ R : ℝ →L[ℝ] TangentSpace Native (top (U : Set P) x),
      (by exact (mfderiv Native 𝓘(ℝ,ℝ)
        (fun y => normalizedFamily A (y,s)) (top (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.id ℝ ℝ ∧
      (by exact (mfderiv Native 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U)
        (top (U : Set P) x)).comp R : ℝ →L[ℝ] ℝ) = 0 := by
  apply top_tangent_rightInverse U (fun y => normalizedFamily A (y,s))
    ((normalizedFamily_smooth A hg).comp (contMDiff_id.prodMk contMDiff_const)) x
  rw [normalizedFamily_top_mfderiv A hg s x]
  exact jointFunction_top_noncritical A ha hband hend hisolated hsmall s hs x hx

end Poincare4D.ActualBoundaryPreservingLevelFlow
