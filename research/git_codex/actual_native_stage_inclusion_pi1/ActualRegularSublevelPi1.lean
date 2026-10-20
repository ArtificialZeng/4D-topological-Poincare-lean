import ActualRegularSublevelDeformation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualNativeStageInclusionPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}

/-- The forward map is LITERALLY the original geometric inclusion. -/
def StrongSublevelRetraction.toHomotopyEquiv {hab : a≤b}
    (S : StrongSublevelRetraction g a b hab) : SublevelSpace g a≃ₕSublevelSpace g b where
  toFun:=sublevelInclusion hab
  invFun:=S.retract
  left_inv:=by rw [S.left_inverse]
  right_inv:=⟨S.deformation.symm⟩

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem StrongSublevelRetraction.inclusion_pi1_bijective {hab : a≤b}
    (S : StrongSublevelRetraction g a b hab) (x : SublevelSpace g a) :
    Bijective (FundamentalGroup.map (sublevelInclusion (g:=g) hab) x) := by
  let e:=S.toHomotopyEquiv
  have h:=fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e x (e.toFun x) rfl
  have heq : FundamentalGroup.mapOfEq e.toFun rfl=FundamentalGroup.map e.toFun x := by
    apply MonoidHom.ext
    intro z
    exact eq_of_heq (VanKampen.fundamentalGroup_mapOfEq_heq_map e.toFun x (e.toFun x) rfl z)
  rw [heq] at h
  exact h

/-- Actual original data produce the isomorphism of the ORIGINAL inclusion's
fundamental-group map, not merely some abstract group isomorphism/homeomorphism. -/
theorem actual_regular_sublevel_inclusion_pi1_bijective
    (D : OriginalMorseData U g f₀ f₁) (hab : a<b)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (x : SublevelSpace g a) :
    Bijective (FundamentalGroup.map (sublevelInclusion (g:=g) hab.le) x) := by
  obtain ⟨S⟩:=exists_actual_regular_sublevel_retraction D hab hreg hBreg hTreg
  exact S.inclusion_pi1_bijective x

end Poincare4D.ActualNativeStageInclusionPi1
