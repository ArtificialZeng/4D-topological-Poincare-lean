import InteriorLevelTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorLevelRoom
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets InteriorCorridorUniform InteriorLevelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {K O : Set (CappedCylinder (U:Set P))}

/-- Closed-time room; compactness is in the time variable. -/
def centralRoom (A : InteriorField g K O) (F : CompleteCorridorFlow A) (T : ℝ) :
    Set (CappedCylinder (U:Set P)) := {x | ∀ s∈Icc (-T) T,F.flow s x∈A.N}

theorem open_centralRoom (A : InteriorField g K O) (F : CompleteCorridorFlow A) (T : ℝ) :
    IsOpen (centralRoom A F T) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ∀ᶠ y in 𝓝 x,∀ s∈Icc (-T) T,F.flow s y∈A.N
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have hcont : Continuous (fun z : CappedCylinder (U:Set P)×ℝ=>F.flow z.2 z.1) :=
    F.smooth.continuous.comp (continuous_snd.prodMk continuous_fst)
  exact hcont.continuousAt.eventually (A.openN.mem_nhds (hx s hs))

theorem contains_centralRoom (A : InteriorField g K O) (F : CompleteCorridorFlow A)
    {T : ℝ} (h : UniformCorridor A F T) : K⊆centralRoom A F T := by
  intro x hx s hs
  exact h.stay x hx s (abs_le.mpr hs)

theorem centralRoom_subset (A : InteriorField g K O) (F : CompleteCorridorFlow A)
    {T : ℝ} (hT : 0≤T) : centralRoom A F T⊆A.N := by
  intro x hx
  simpa only [F.initial] using hx 0 ⟨by linarith,hT⟩

theorem height_on_room (D₀ : OriginalMorseData U g f₀ f₁)
    (A : InteriorField g K O) (F : CompleteCorridorFlow A) {T : ℝ} (hT : 0<T)
    (x : CappedCylinder (U:Set P)) (hx : x∈centralRoom A F T)
    (t : ℝ) (ht : |t|<T/2) : g (F.flow t x)=g x+t := by
  apply height_of_whole_stay D₀ A F x t
  intro s hs
  apply hx s
  exact abs_le.mp (intermediate_abs_le hT.le (by linarith) hs)

end Poincare4D.InteriorLevelRoom
