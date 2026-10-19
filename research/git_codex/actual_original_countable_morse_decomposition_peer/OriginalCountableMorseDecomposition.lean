import ActualMorseDecomposition
import ActualCappedGlobalMorse
import UniverseActualPunctureSmoothing

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalCountableMorseDecomposition
open ProperCobordism NativeComparisonTransport CountableBufferedAttachments
open CountableMorseSupplier DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Output data on one literal original capped cylinder. Every Morse family,
source stage, literal transition and realization below is PRODUCED. The field
`realization` is a Morse source colimit, not a product with an interval. -/
structure OriginalRealization (U : Opens P) where
  cap_nonempty : (U : Set P).Nonempty
  cap_euclidean : Nonempty (U ≃ₜ Euclidean4)
  cap_disk : ∃d : Disk 4 → P, IsClosedEmbedding d ∧
    d '' diskInterior 4 = (U : Set P) ∧
    ∃φ : OpenPartialHomeomorph P Euclidean4,
      φ.source = (U : Set P) ∧ φ.target = UnitCap Euclidean4
  contractible : ContractibleSpace (CappedCylinder (U:Set P))
  simply_connected : SimplyConnectedSpace (CappedCylinder (U:Set P))
  simply_connected_at_infinity : SimplyConnectedAtInfinity (CappedCylinder (U:Set P))
  bottom_retraction : C(CappedCylinder (U:Set P),P)
  top_retraction : C(CappedCylinder (U:Set P),U)
  bottom_deformation : (ContinuousMap.id (CappedCylinder (U:Set P))).HomotopyRel
    ((bottom (U:Set P)).comp bottom_retraction) (range (bottom (U:Set P)))
  top_deformation : (ContinuousMap.id (CappedCylinder (U:Set P))).HomotopyRel
    ((top (U:Set P)).comp top_retraction) (range (top (U:Set P)))
  original_exhaustion : CompactExhaustion (CappedCylinder (U:Set P))
  bottom_retracts : bottom_retraction.comp (bottom (U:Set P))=ContinuousMap.id P
  top_retracts : top_retraction.comp (top (U:Set P))=ContinuousMap.id U
  bottom_proper : IsProperMap (bottom (U:Set P))
  top_proper : IsProperMap (top (U:Set P))
  bottom_retraction_proper : IsProperMap bottom_retraction
  top_retraction_proper : IsProperMap top_retraction
  bottom_deformation_proper : IsProperMap bottom_deformation
  top_deformation_proper : IsProperMap top_deformation
  original_control : ∀n, ProperEndExhaustion.StepControl
    (bottom (U:Set P)) (top (U:Set P)) bottom_deformation.toHomotopy.toContinuousMap
    top_deformation.toHomotopy.toContinuousMap (original_exhaustion n) (original_exhaustion (n+1))
  function : CappedCylinder (U:Set P)→ℝ
  bottom_function : P→ℝ
  top_function : U→ℝ
  data : OriginalMorseData U function bottom_function top_function
  function_bounded_below : ∀x, -3<function x
  bottom_baseline : ∀x, function (bottom (U:Set P) x)=bottom_function x
  top_baseline : ∀x, function (top (U:Set P) x)=top_function x
  inputs : MorseInputs U function bottom_function top_function
  neighborhood_eq : inputs.neighborhood=data.neighborhood
  exhaustion : CompactExhaustion (CappedCylinder (U:Set P))
  exhaustion_eq : ∀n, exhaustion n={x | function x ≤ inputs.level n}
  original_exhaustion_inside : ∀n, original_exhaustion n⊆interior (exhaustion n)
  control : ∀n, ProperEndExhaustion.StepControl
    (bottom (U:Set P)) (top (U:Set P)) bottom_deformation.toHomotopy.toContinuousMap
    top_deformation.toHomotopy.toContinuousMap (exhaustion n) (exhaustion (n+1))
  realization : actualColimit inputs data.smooth data.sublevels bottom_baseline top_baseline
    ≃ₜ CappedCylinder (U:Set P)
  realization_eq : realization=actualCountableHomeomorph inputs data.smooth data.sublevels
    bottom_baseline top_baseline
  point : ∀n x, realization
    (colimitInclusion inputs data.smooth data.sublevels bottom_baseline top_baseline n x)=
      ((stages inputs data.smooth data.sublevels bottom_baseline top_baseline n).homeo x).val
  ends : ∀z, (realization z∈range (bottom (U:Set P)) ↔
      z∈colimitBottomTrace inputs data.smooth data.sublevels bottom_baseline top_baseline) ∧
    (realization z∈range (top (U:Set P)) ↔
      z∈colimitTopTrace inputs data.smooth data.sublevels bottom_baseline top_baseline)
  closed_stages : ∀n, Topology.IsClosedEmbedding
    (colimitInclusion inputs data.smooth data.sublevels bottom_baseline top_baseline n)

/-- Original Type-0 homotopy sphere to the genuine countable all-stratum
Morse source realization on its SAME puncture and SAME actual W. No smoothing,
Morse function, family, selected level, flow, source map or compatibility
certificate is an input. This does NOT assert cancellation or a bare product. -/
theorem exists_original_countable_morse_decomposition
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      ∃hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc;
        ∃U : Opens ({p}ᶜ : Set M), Nonempty (OriginalRealization U) := by
  obtain ⟨c,hc⟩ := ActualPunctureSmoothing.exists_actual_puncture_smoothing h p
  refine ⟨c,hc,?_⟩
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨U,hUn,hUe,hcap,hWc,hWsc,hWsci,a,b,R,S,K,
      hab,hbt,hi,hj,ha,hb,hR,hS,hK,hd⟩ :=
    CappedGlobalMorse.exists_actual_global_morse_cobordism h p c hc
  obtain ⟨g,f₀,f₁,hg,hpg,hlower,hsub,hgm,hfinite,
    hf₀,hp₀,hm₀,hf₁,hp₁,hm₁,hg₀,hg₁,hbd,hforms⟩ := hd
  obtain ⟨N,hN,hbN,hNC⟩ := hbd
  obtain ⟨NB,NT,hNB,hNT,hBN,hTN,hBform,_hTmem,hTform⟩ := hforms
  let D : OriginalMorseData U g f₀ f₁ := {
    smooth := hg
    proper := hpg
    sublevels := hsub
    morse := hgm
    finite := hfinite
    bottom_smooth := hf₀
    bottom_proper := hp₀
    bottom_morse := hm₀
    top_smooth := hf₁
    top_proper := hp₁
    top_morse := hm₁
    neighborhood := N
    neighborhood_open := hN
    boundary_in := hbN
    noncritical := hNC
    bottom_neighborhood := NB
    top_neighborhood := NT
    bottom_open := hNB
    top_open := hNT
    bottom_in := hBN
    top_in := hTN
    bottom_form := hBform
    top_form := hTform }
  have hbottom : ∀x, g (bottom (U:Set ({p}ᶜ:Set M)) x)=f₀ x := fun x => congrFun hg₀ x
  have htop : ∀x, g (top (U:Set ({p}ᶜ:Set M)) x)=f₁ x := fun x => congrFun hg₁ x
  obtain ⟨A,hAN,Q,hQ,hKQ,hctrl,E,hE,hpoint,hends,hclosed⟩ :=
    exists_actual_countable_decomposition_from_original_morse_data D hbottom htop
      R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap K hK
  exact ⟨U,⟨{
    cap_nonempty := hUn, cap_euclidean := hUe, cap_disk := hcap,
    contractible := hWc, simply_connected := hWsc, simply_connected_at_infinity := hWsci,
    bottom_retraction := a, top_retraction := b,
    bottom_deformation := R, top_deformation := S,
    original_exhaustion := K, bottom_retracts := hab, top_retracts := hbt,
    bottom_proper := hi, top_proper := hj,
    bottom_retraction_proper := ha, top_retraction_proper := hb,
    bottom_deformation_proper := hR, top_deformation_proper := hS,
    original_control := hK,
    function := g, bottom_function := f₀, top_function := f₁, data := D,
    function_bounded_below := hlower, bottom_baseline := hbottom, top_baseline := htop,
    inputs := A, neighborhood_eq := hAN, exhaustion := Q, exhaustion_eq := hQ,
    original_exhaustion_inside := hKQ, control := hctrl,
    realization := E, realization_eq := hE, point := hpoint, ends := hends,
    closed_stages := hclosed }⟩⟩

end Poincare4D.OriginalCountableMorseDecomposition
