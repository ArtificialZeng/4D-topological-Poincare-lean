import ActualRegularSublevelPi1

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualFiniteHighSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualNativeStageInclusionPi1
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b c:ℝ}

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- A genuine original strong deformation supplies the missing target
path connectedness; no target connectivity is an input. -/
theorem upper_pathConnected_of_strong_retraction {hab:a≤b}
    (S:StrongSublevelRetraction g a b hab) [PathConnectedSpace (SublevelSpace g a)] :
    PathConnectedSpace (SublevelSpace g b) := by
  let i:=sublevelInclusion (g:=g) hab
  have hpath (x:SublevelSpace g b):Joined x (i (S.retract x)) := by
    refine ⟨{toFun:=fun t=>S.deformation (t,x)
             continuous_toFun:=S.deformation.continuous.comp (continuous_id.prodMk continuous_const)
             source':=S.deformation.map_zero_left x
             target':=S.deformation.map_one_left x}⟩
  refine ⟨Nonempty.map i inferInstance,?_⟩
  intro x y
  exact ((hpath x).trans ((PathConnectedSpace.joined (S.retract x) (S.retract y)).map
    i.continuous)).trans (hpath y).symm

/-- The actual whole regular band produces BOTH the literal inclusion's
pi1 bijection and target path connectedness on the SAME actual original sets. -/
theorem actual_regular_connected_inclusion_pi1
    (D:OriginalMorseData U g f₀ f₁) (hab:a<b)
    (hreg:∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    [PathConnectedSpace (SublevelSpace g a)] :
    PathConnectedSpace (SublevelSpace g b) ∧
      ∀x:SublevelSpace g a,
        Bijective (FundamentalGroup.map (sublevelInclusion (g:=g) hab.le) x) := by
  obtain ⟨S⟩:=exists_actual_regular_sublevel_retraction D hab hreg hB hT
  exact ⟨upper_pathConnected_of_strong_retraction S,fun x=>S.inclusion_pi1_bijective x⟩

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Composition remains the LITERAL natural sublevel inclusion; actual
intermediate basepoints are retained by FundamentalGroup.map composition. -/
theorem sublevel_inclusion_pi1_trans (hab:a≤b) (hbc:b≤c)
    (hfirst:∀x:SublevelSpace g a,
      Bijective (FundamentalGroup.map (sublevelInclusion (g:=g) hab) x))
    (hsecond:∀x:SublevelSpace g b,
      Bijective (FundamentalGroup.map (sublevelInclusion (g:=g) hbc) x)) :
    ∀x:SublevelSpace g a,
      Bijective (FundamentalGroup.map (sublevelInclusion (g:=g) (hab.trans hbc)) x) := by
  intro x
  have heq:sublevelInclusion (g:=g) (hab.trans hbc)=
      (sublevelInclusion (g:=g) hbc).comp (sublevelInclusion (g:=g) hab) := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    rfl
  rw [heq]
  have hmap:FundamentalGroup.map ((sublevelInclusion (g:=g) hbc).comp
      (sublevelInclusion (g:=g) hab)) x=
      (FundamentalGroup.map (sublevelInclusion (g:=g) hbc) (sublevelInclusion (g:=g) hab x)).comp
        (FundamentalGroup.map (sublevelInclusion (g:=g) hab) x) := by
    ext z
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  exact (hsecond _).comp (hfirst x)

end Poincare4D.ActualFiniteHighSlabPi1
