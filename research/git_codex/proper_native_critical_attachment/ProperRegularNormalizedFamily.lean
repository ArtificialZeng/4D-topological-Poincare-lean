import ProperNormalizedStrip
import GlobalBoundaryRegularity

/-! Proper-height generalization of the existing FullRegularNormalizedFamily proof.
The old compact-sublevel assumption is replaced by an actually proved proper-height
compact thin strip. No original source is modified.

Actual smooth normalized family with a compact uniform strip and genuine
regular restrictions to both original ends. The common isolated band and the
small roundings are constructed internally from the original finite critical
value data. No flow, product structure or disk embedding theorem is asserted. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ProperNativeCriticalAttachment

open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily ActualGlobalBoundaryRegularity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- On the SAME actual capped W, supply a genuine normalized smooth family
whose whole parameter strip is compact and regular in the ambient native
model AND in the E4 restrictions to both original boundary ends.

There is no external isolated-band, chosen-rounding, small-b or regularity
certificate. Distinct points and all three strata may share the value c. -/
theorem exists_proper_full_regular_normalized_family [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hproper : IsProperMap g)
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
        (normalizedFamily A) ∧
      (∀ x, normalizedFamily A (x,1) = g x-c-A.b/4) ∧
      IsCompact {z : CappedCylinder (U : Set P) × ℝ |
        |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1} ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : CappedCylinder (U : Set P),
        |normalizedFamily A (x,s)| ≤ 2*(A.b/200) →
        mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ)
          (fun y => normalizedFamily A (y,s)) x ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : P,
        |normalizedFamily A (bottom (U : Set P) x,s)| ≤ 2*(A.b/200) →
        mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
          (fun y : P => normalizedFamily A (bottom (U : Set P) y,s)) x ≠ 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : U,
        |normalizedFamily A (top (U : Set P) x,s)| ≤ 2*(A.b/200) →
        mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ)
          (fun y : U => normalizedFamily A (top (U : Set P) y,s)) x ≠ 0) := by
  obtain ⟨a,ha,hband,hisolated,hbottom_isolated,htop_isolated⟩ :=
    common_band_checkpoint F hends c hc
  let ρ := min η (a/2)
  have hρ : 0 < ρ := lt_min hη (half_pos ha)
  obtain ⟨A⟩ := joint_roundings_input F c ρ hρ
  have hba : A.b ≤ a/2 := A.small.trans (min_le_right η (a/2))
  have hsmall : A.b/4+2*(A.b/200) ≤ a := by
    have hb := A.positive
    linarith
  have hclosedband : Icc (c-a) (c+a) ⊆ Icc u v := hband.trans Ioo_subset_Icc_self
  refine ⟨ρ,hρ,min_le_left _ _,A,normalizedFamily_smooth A hg,
    normalizedFamily_one A,normalizedFamily_compact_strip_of_proper A hg hproper,?_,?_,?_⟩
  · intro s hs x hx
    exact normalizedFamily_noncritical_of_isolated_band A hg ha hclosedband
      hisolated hsmall s hs x hx
  · intro s hs x hx
    have hr := jointFunction_bottom_noncritical A ha hclosedband hbottom
      hbottom_isolated hsmall s hs x hx
    exact ActualJointBoundaryRegularity.noncritical_of_eventuallyEq_add_const hr
      (Filter.Eventually.of_forall (fun y => by
        show normalizedFamily A (bottom (U : Set P) y,s) =
          jointFunction A (bottom (U : Set P) y,s)+(-c+(A.b/4)*(1-2*s))
        unfold normalizedFamily
        ring))
  · intro s hs x hx
    have hr := jointFunction_top_noncritical A ha hclosedband htop
      htop_isolated hsmall s hs x hx
    exact ActualJointBoundaryRegularity.noncritical_of_eventuallyEq_add_const hr
      (Filter.Eventually.of_forall (fun y => by
        show normalizedFamily A (top (U : Set P) y,s) =
          jointFunction A (top (U : Set P) y,s)+(-c+(A.b/4)*(1-2*s))
        unfold normalizedFamily
        ring))

end Poincare4D.ProperNativeCriticalAttachment
