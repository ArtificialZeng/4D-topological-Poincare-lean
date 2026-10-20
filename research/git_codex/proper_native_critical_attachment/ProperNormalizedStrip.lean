import ActualRelativeAllCellAttachment

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperNativeCriticalAttachment
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily NativeComparisonTransport

/-- Proper height, rather than compact sublevels, supplies a genuine compact
cover. This applies equally to a height and its negative. -/
theorem sigmaCompactSpace_of_proper_height {X : Type*} [TopologicalSpace X]
    (g : X→ℝ) (hp : IsProperMap g) : SigmaCompactSpace X := by
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  refine ⟨fun n:ℕ=>g ⁻¹' Icc (-(n:ℝ)) (n:ℝ),
    fun n=>hp.isCompact_preimage isCompact_Icc,?_⟩
  ext x
  simp only [mem_iUnion,mem_preimage,mem_Icc,mem_univ,iff_true]
  obtain ⟨n,hn⟩:=exists_nat_ge |g x|
  exact ⟨n,abs_le.mp hn⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀:P→ℝ} {f₁:U→ℝ} {u v c η:ℝ}
  {N:Set (CappedCylinder (U:Set P))} {F:JointFamily U g f₀ f₁ u v N}

/-- The actual thin strip is compact for a PROPER height. Outside the
proved compact original kernel union, the family equals the old height, so
both strip bounds give a compact closed HEIGHT BAND, never a whole sublevel.
This discharges the negative-height compactness obstacle honestly. -/
theorem normalizedFamily_compact_strip_of_proper
    (A:JointRoundings F c η) (hg:ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hp:IsProperMap g) :
    IsCompact {z:CappedCylinder (U:Set P)×ℝ |
      |normalizedFamily A z|≤2*(A.b/200) ∧ z.2∈Icc (0:ℝ) 1} := by
  let d:ℝ:=2*(A.b/200)
  let K:=allKernels A ∪ g ⁻¹' Icc (c-A.b/4-d) (c+A.b/4+d)
  have hK:IsCompact K:=(allKernels_isCompact A).union
    (hp.isCompact_preimage isCompact_Icc)
  apply (hK.prod isCompact_Icc).of_isClosed_subset
  · exact (isClosed_le (normalizedFamily_smooth A hg).continuous.abs continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  · intro z hz
    refine ⟨?_,hz.2⟩
    by_cases hk:z.1∈allKernels A
    · exact Or.inl hk
    · apply Or.inr
      have h:=abs_le.mp hz.1
      have he:normalizedFamily A z=g z.1-c+(A.b/4)*(1-2*z.2):=by
        unfold normalizedFamily
        rw [jointFunction_off_allKernels A z.1 hk z.2]
      rw [he] at h
      change c-A.b/4-d≤g z.1 ∧ g z.1≤c+A.b/4+d
      dsimp [d]
      constructor <;> nlinarith [hz.2.1,hz.2.2,A.positive]

end Poincare4D.ProperNativeCriticalAttachment
