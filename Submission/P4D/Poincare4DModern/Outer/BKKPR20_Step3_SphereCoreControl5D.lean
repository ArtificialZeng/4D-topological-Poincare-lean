import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

section SphereCore

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid : Type} [MetricSpace M_mid] [SecondCountableTopology M_mid] [ChartedSpace Euc4 M_mid]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}

variable (A : BKKPR20Step2Data5D hU Wctrl orient)

/-- The original core is contained in the actual lower handle tube, not merely in
the larger annular framing. -/
theorem BKKPR20Step2Data5D.belt_core_subset_loTube (i : A.ι) :
    Set.range (A.belt i).core ⊆ Set.range (A.R.loTube i) := by
  rintro _ ⟨θ, rfl⟩
  refine ⟨(⟨0, mem_closedBall_self (by norm_num)⟩, θ), ?_⟩
  refine (A.hloTube_eq i ⟨0, mem_closedBall_self (by norm_num)⟩ θ).trans ?_
  change (A.belt i).framing (θ, ⟨A.cS i • 0, _⟩) = (A.belt i).framing (θ, ⟨0, _⟩)
  congr 2
  apply Subtype.ext
  simp

/-- The original core is contained in the actual upper handle tube. -/
theorem BKKPR20Step2Data5D.att_core_subset_hiTube (j : A.κ) :
    Set.range (A.att j).core ⊆ Set.range (A.R.hiTube j) := by
  rintro _ ⟨θ, rfl⟩
  refine ⟨(θ, ⟨0, mem_closedBall_self (by norm_num)⟩), ?_⟩
  refine (A.hhiTube_eq j θ ⟨0, mem_closedBall_self (by norm_num)⟩).trans ?_
  change (A.att j).framing (θ, ⟨A.cT j • 0, _⟩) = (A.att j).framing (θ, ⟨0, _⟩)
  congr 2
  apply Subtype.ext
  simp

theorem BKKPR20Step2Data5D.combinedSphere_injective :
    ∀ i, Function.Injective (SmoothOuterCollarSystem.sph A.belt A.att i).core := by
  intro i
  cases i with
  | inl i => exact A.hbelt_inj i
  | inr j => exact A.hatt_inj j

theorem BKKPR20Step2Data5D.combinedSphere_bijective_fderiv :
    ∀ (i : A.ι ⊕ A.κ) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((SmoothOuterCollarSystem.sph A.belt A.att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (SmoothOuterCollarSystem.sph A.belt A.att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))) := by
  intro i s v
  cases i with
  | inl i => exact A.hbelt_bij i s v
  | inr j => exact A.hatt_bij j s v

theorem BKKPR20Step2Data5D.combinedSphere_core_locallyFinite :
    LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph A.belt A.att i).core) := by
  have hl : LocallyFinite (fun i => Set.range (A.belt i).core) :=
    A.R.locallyFinite_loTube.subset A.belt_core_subset_loTube
  have hu : LocallyFinite (fun j => Set.range (A.att j).core) :=
    A.R.locallyFinite_hiTube.subset A.att_core_subset_hiTube
  apply locallyFinite_sum.mpr
  exact ⟨hl, hu⟩

/-- Distinct belt cores are disjoint, distinct attaching cores are disjoint, and
mixed intersections are finite. -/
theorem BKKPR20Step2Data5D.combinedSphere_core_inter_finite :
    ∀ i j, i ≠ j →
      (Set.range (SmoothOuterCollarSystem.sph A.belt A.att i).core ∩
        Set.range (SmoothOuterCollarSystem.sph A.belt A.att j).core).Finite := by
  have hcross (i : A.ι) (j : A.κ) :
      (Set.range (A.belt i).core ∩ Set.range (A.att j).core).Finite := by
    refine ((A.hfin i j).image fun q => (A.belt i).core q.1).subset ?_
    rintro m ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), hx.trans hy.symm, hx⟩
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (Set.range (A.belt i).core ∩ Set.range (A.belt j).core).Finite
      have hne : i ≠ j := fun h => hij (congrArg Sum.inl h)
      have hd : Disjoint (Set.range (A.belt i).core) (Set.range (A.belt j).core) :=
        (A.R.disjoint_loTube hne).mono (A.belt_core_subset_loTube i) (A.belt_core_subset_loTube j)
      rw [Set.disjoint_iff_inter_eq_empty.mp hd]
      exact Set.finite_empty
    | inr j => exact hcross i j
  | inr i =>
    cases j with
    | inl j =>
      change (Set.range (A.att i).core ∩ Set.range (A.belt j).core).Finite
      rw [Set.inter_comm]
      exact hcross j i
    | inr j =>
      change (Set.range (A.att i).core ∩ Set.range (A.att j).core).Finite
      have hne : i ≠ j := fun h => hij (congrArg Sum.inr h)
      have hd : Disjoint (Set.range (A.att i).core) (Set.range (A.att j).core) :=
        (A.R.disjoint_hiTube hne).mono (A.att_core_subset_hiTube i) (A.att_core_subset_hiTube j)
      rw [Set.disjoint_iff_inter_eq_empty.mp hd]
      exact Set.finite_empty

end SphereCore

#print axioms BKKPR20Step2Data5D.combinedSphere_injective
#print axioms BKKPR20Step2Data5D.combinedSphere_bijective_fderiv
#print axioms BKKPR20Step2Data5D.combinedSphere_core_locallyFinite
#print axioms BKKPR20Step2Data5D.combinedSphere_core_inter_finite

end Poincare4DModern.Outer
