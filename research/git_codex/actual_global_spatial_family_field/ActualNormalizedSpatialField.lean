import NativeSpatialFieldAssembly

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalSpatialFamilyField
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch HCAllStrataCriticalValueContract
open ActualJointGlobalRegularFamily ActualFullRegularJointFamily NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- The actual compact sublevels supply sigma compactness internally. -/
theorem sigmaCompactSpace_of_compact_sublevels
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a}) :
    SigmaCompactSpace (CappedCylinder (U : Set P)) := by
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  refine ⟨fun n : ℕ => {x | g x ≤ (n : ℝ)},fun n => hsub (n : ℝ),?_⟩
  ext x
  simp only [mem_iUnion,mem_ofPred_eq,mem_univ,iff_true]
  exact exists_nat_ge (g x)

/-- The SAME actual F produces the original normalized H, compact moving
strip, all three original regularities, and the existing compact native
SpatialFamilyField. Precisely the two not-yet-proved local boundary producers
remain explicit function parameters. This is a conditional assembly theorem,
not a claim that these local producers or moving transport have been proved. -/
theorem exists_actual_spatial_family_field_of_boundary_inputs
    (F : JointFamily U g f₀ f₁ u v N)
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ a : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ a})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (bottomLocal : ∀ (H : CappedCylinder (U : Set P) × ℝ → ℝ),
      ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H → ∀ s (x : P),
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : P => H (bottom (U : Set P) y,s)) x ≠ 0 →
      LocalSpatialFieldAt U H (bottom (U : Set P) x,s))
    (topLocal : ∀ (H : CappedCylinder (U : Set P) × ℝ → ℝ),
      ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ H → ∀ s (x : U),
      mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun y : U => H (top (U : Set P) y,s)) x ≠ 0 →
      LocalSpatialFieldAt U H (top (U : Set P) x,s)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
      ContMDiff (nativeModel.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (normalizedFamily A) ∧
      (∀ x, normalizedFamily A (x,1) = g x-c-A.b/4) ∧
      IsCompact {z : CappedCylinder (U : Set P) × ℝ |
        |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1} ∧
      Nonempty (SpatialFamilyField U (normalizedFamily A)
        {z | |normalizedFamily A z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1}) := by
  obtain ⟨ρ,hρ,hρη,A,hH,hone,hK,hreg,hBreg,hTreg⟩ :=
    exists_actual_full_regular_normalized_family F hends c hc η hη hg hsub hbottom htop
  let : SigmaCompactSpace (CappedCylinder (U : Set P)) :=
    sigmaCompactSpace_of_compact_sublevels hsub
  let H := normalizedFamily A
  let K : Set (CappedCylinder (U : Set P) × ℝ) :=
    {z | |H z| ≤ 2*(A.b/200) ∧ z.2 ∈ Icc (0 : ℝ) 1}
  have hlocal : ∀ z ∈ K, LocalSpatialFieldAt U H z := by
    apply local_spatial_fields_of_boundary_inputs U H hH K
    · intro z hz
      exact hreg z.2 hz.2 z.1 hz.1
    · intro s x hx
      exact hBreg s hx.2 x hx.1
    · intro s x hx
      exact hTreg s hx.2 x hx.1
    · exact bottomLocal H hH
    · exact topLocal H hH
  exact ⟨ρ,hρ,hρη,A,hH,hone,hK,spatial_family_field_of_local_inputs U H K hK hlocal⟩

end Poincare4D.ActualGlobalSpatialFamilyField
