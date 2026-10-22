import SmoothLevelReach

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.SmoothLevelActual
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets SmoothLevelTargets SmoothLevelReach
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Smooth INSIDE the literal original regular level with its actual atlas.
Only its genuine interior open subset is used; SAME W is never boundaryless. -/
theorem actualSmoothLevelPathTarget_holds :
    actualSmoothLevelPathTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ l h c R hc x0 x1 p hpLevel hpInterior
  let _ := bandLevelChartedSpace R D₀.smooth c hc
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g c) :=
    actualFullLevel_isManifold U g D₀.smooth c
      (bandInteriorRegular R c hc) (bandBottomRegular R c hc) (bandTopRegular R c hc)
  let V : Opens (FullLevel U g c) := ⟨
    (Subtype.val : FullLevel U g c→CappedCylinder (U:Set P)) ⁻¹' nativeModel.interior _,
    (nativeModel.isOpen_interior (n:=∞) (by simp)).preimage continuous_subtype_val⟩
  have hVi : ∀w∈V,(𝓡∂ 4).IsInteriorPoint w := by
    intro w hw
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint w).mpr
    intro hb
    have he := (actualFullLevel_boundary_iff U g D₀.smooth c
      (bandInteriorRegular R c hc) (bandBottomRegular R c hc) (bandTopRegular R c hc) w).mp hb
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint w.val).mp hw
    change w.val∈nativeModel.boundary _
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact he
  have h0 : g x0=c := by
    have H := hpLevel 0
    rwa [p.source] at H
  have h1 : g x1=c := by
    have H := hpLevel 1
    rwa [p.target] at H
  let xx : FullLevel U g c := ⟨x0,h0⟩
  let yy : FullLevel U g c := ⟨x1,h1⟩
  let q : Path xx yy := {
    toFun := fun t=>⟨p t,hpLevel t⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  have hq : range q⊆V := by
    rintro w ⟨t,rfl⟩
    exact hpInterior t
  obtain ⟨beta,hbeta⟩ := stationarySmoothPathTarget_holds
    (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 4) (FullLevel U g c) (𝓡∂ 4) V hVi xx yy q hq
  let alpha : ℝ→CappedCylinder (U:Set P) := fun t=>(beta t).val
  have hs : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ alpha :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth c
      (bandInteriorRegular R c hc) (bandBottomRegular R c hc) (bandTopRegular R c hc)).comp hbeta.smooth
  have hl : ∀t,g (alpha t)=c := fun t=>(beta t).property
  have hi : ∀t,nativeModel.IsInteriorPoint (alpha t) :=
    fun t=>hbeta.range ⟨t,rfl⟩
  obtain ⟨eps,heps,he0,he1⟩ := hbeta.stationary
  have ha0 : ∀t<eps,alpha t=x0 := by
    intro t ht
    exact congrArg Subtype.val (he0 t ht)
  have ha1 : ∀t,1-eps<t→alpha t=x1 := by
    intro t ht
    exact congrArg Subtype.val (he1 t ht)
  exact ⟨alpha,{
    path := {
      smooth := hs
      level := fun t _=>hl t
      interior := fun t _=>hi t
      start := ha0 0 heps
      finish := ha1 1 (by linarith) }
    level := hl
    interior := hi
    stationary := ⟨eps,heps,ha0,ha1⟩ }⟩

#print axioms actualSmoothLevelPathTarget_holds
end Poincare4D.SmoothLevelActual
