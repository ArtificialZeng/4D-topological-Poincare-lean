import B2STwoChartScalar

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
open BoundaryCompatibleSeed (height)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {f : W U → ℝ} {a b : ℝ} {crit : Finset (W U)}
  {G E : GradientLikeStrip fiveModel f a b crit}

omit [T2Space P] in
private theorem originalFlow_tangentToEnds (F : RelativeGradientFlow G) :
    NativeFlow.TangentToEnds U (toNativeField G.V) := by
  intro x hx
  have hheight : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)))
  have hconst : ∀ t : ℝ, height U (F.flow t x) = height U x := by
    intro t
    rcases hx with hx | hx
    · obtain ⟨u, hu⟩ := (F.ends x t).1.mpr hx
      obtain ⟨v, hv⟩ := hx
      rw [← hu, ← hv]
      rfl
    · obtain ⟨u, hu⟩ := (F.ends x t).2.mpr hx
      obtain ⟨v, hv⟩ := hx
      rw [← hu, ← hv]
      rfl
  have hd : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) (height U) (F.flow 0 x) :=
    hheight.contMDiffAt.mdifferentiableAt (by simp)
  have hc := hd.hasMFDerivAt.comp 0 (F.native_integral x 0)
  have hfd := hasMFDerivAt_iff_hasFDerivAt.1 hc
  let L := mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) (F.flow 0 x)
  let v := toNativeField G.V (F.flow 0 x)
  let velocity : ℝ := L v
  have hL : L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      ContinuousLinearMap.toSpanSingleton ℝ velocity := by
    apply ContinuousLinearMap.ext
    intro r
    change L (((1 : ℝ →L[ℝ] ℝ) r) • v) = r • velocity
    rw [map_smul]
    rfl
  have hd' : HasDerivAt (height U ∘ fun t => F.flow t x) velocity 0 :=
    hasDerivAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv hL)
  have hz : HasDerivAt (height U ∘ fun t => F.flow t x) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (height U x)).congr_of_eventuallyEq
      (Eventually.of_forall hconst)
  have he : (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) (F.flow 0 x))
      (toNativeField G.V (F.flow 0 x)) = 0 := hd'.unique hz
  rw [F.initial] at he
  exact he

/-- A positive scalar rescaling of the existing native dynamics supplies
a new complete flow, with the original ends preserved. -/
theorem exists_original_reparam_flow (F : RelativeGradientFlow G)
    {φ : W U → ℝ} (hφ : Continuous φ) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ x, m ≤ φ x ∧ φ x ≤ M) (hV : ∀ x, E.V x = φ x • G.V x) :
    ∃ F' : RelativeGradientFlow E, ∀ x, ∃ τ : ℝ → ℝ,
      StrictMono τ ∧ τ 0 = 0 ∧ Surjective τ ∧ ∀ t, F'.flow t x = F.flow (τ t) x := by
  have hold := originalFlow_tangentToEnds F
  have htan : NativeFlow.TangentToEnds U (toNativeField E.V) := by
    intro x hx
    have he : toNativeField E.V x = φ x • toNativeField G.V x := by
      simp only [toNativeField, hV, map_smul]
      rfl
    rw [he, map_smul, map_smul, hold x hx, smul_zero]
  obtain ⟨F'⟩ := exists_relative_gradient_flow E htan
  exact ⟨F', fun x => PositiveTimeChange.exists_native_reparam F F' hφ hm hb hV x⟩

omit [T2Space P] in
/-- The flow comparison transports limits in both directions, also for
starting points that are not on the distinguished orbit. -/
theorem reparam_flow_limits (F : RelativeGradientFlow G) (F' : RelativeGradientFlow E)
    (x y : W U) {τ : ℝ → ℝ} (hτ : StrictMono τ) (hs : Surjective τ)
    (heq : ∀ t, F'.flow t x = F.flow (τ t) x) :
    (Tendsto (fun t => F'.flow t x) atTop (𝓝 y) ↔
      Tendsto (fun t => F.flow t x) atTop (𝓝 y)) ∧
    (Tendsto (fun t => F'.flow t x) atBot (𝓝 y) ↔
      Tendsto (fun t => F.flow t x) atBot (𝓝 y)) := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτ hs
  have hcomp : (fun t => F'.flow t x) = (fun t => F.flow t x) ∘ e := funext heq
  have hinv : (fun t => F.flow t x) = (fun t => F'.flow t x) ∘ e.symm := by
    rw [hcomp]
    funext t
    simp
  constructor
  · exact ⟨fun h => hinv ▸ h.comp e.symm.tendsto_atTop,
      fun h => hcomp ▸ h.comp e.tendsto_atTop⟩
  · exact ⟨fun h => hinv ▸ h.comp e.symm.tendsto_atBot,
      fun h => hcomp ▸ h.comp e.tendsto_atBot⟩

omit [T2Space P] in
theorem reparam_flow_rays (F : RelativeGradientFlow G) (F' : RelativeGradientFlow E)
    (x : W U) {τ : ℝ → ℝ} (hτ : StrictMono τ) (hz : τ 0 = 0) (hs : Surjective τ)
    (heq : ∀ t, F'.flow t x = F.flow (τ t) x) :
    (fun t => F'.flow t x) '' Ici 0 = (fun t => F.flow t x) '' Ici 0 ∧
    (fun t => F'.flow t x) '' Iic 0 = (fun t => F.flow t x) '' Iic 0 := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ hτ hs
  have hcomp : (fun t => F'.flow t x) = (fun t => F.flow t x) ∘ e := funext heq
  have he0 : e 0 = 0 := hz
  have hIci : e '' (Ici 0 : Set ℝ) = Ici 0 := by rw [e.image_Ici, he0]
  have hIic : e '' (Iic 0 : Set ℝ) = Iic 0 := by rw [e.image_Iic, he0]
  rw [hcomp]
  constructor
  · calc
      _ = (fun t => F.flow t x) '' (e '' Ici 0) := (image_image _ _ _).symm
      _ = _ := congrArg (fun s => (fun t => F.flow t x) '' s) hIci
  · calc
      _ = (fun t => F.flow t x) '' (e '' Iic 0) := (image_image _ _ _).symm
      _ = _ := congrArg (fun s => (fun t => F.flow t x) '' s) hIic

end Poincare4D.B2S
