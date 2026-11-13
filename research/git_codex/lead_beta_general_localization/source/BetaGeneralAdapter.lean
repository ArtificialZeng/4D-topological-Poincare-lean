import BetaLayerLocalization
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaLocalization

/-- The same literal interior and image, with no compact active core. -/
def interiorMap {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U : Set X) : C(↥U,↥(q '' U)) :=
  ⟨BetaSphereBridge.imageMap q U,(q.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Named topological inputs for the same-collar splice. -/
structure InteriorConditions {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U : Set X) : Prop where
  proper : IsProperMap q
  surjective : Function.Surjective q
  open_source : IsOpen U
  open_target : IsOpen (q '' U)
  saturated : q ⁻¹' (q '' U) = U
  regular_complement : ∀ x, x ∉ U → ∀ z, q z = q x → z = x

/-- A cofinal capped-layer geometry package, not a majorant conclusion. -/
structure InteriorLayers {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U A : Set X) where
  cover : LayerCover ↥(q '' U)
  caps : ∀ n, CappedLayer (interiorMap q U) (cover.band n) (cover.wall n) (Subtype.val ⁻¹' A)

theorem interior_layer_localization {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (U A : Set X) (hc : InteriorConditions q U) (d : InteriorLayers q U A) :
    CollarEndpoint.RelativeMajorantApproximation q A := by
  let e : ↥U ≃ₜ ↥(q ⁻¹' (q '' U)) := Homeomorph.setCongr hc.saturated.symm
  have hp : IsProperMap (interiorMap q U) := by
    change IsProperMap ((q '' U).restrictPreimage q ∘ e)
    exact (hc.proper.restrictPreimage (q '' U)).comp e.isProperMap
  have hs : Function.Surjective (interiorMap q U) := by
    rintro ⟨y,x,hx,hxy⟩
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  have hrel := betaLocalization_holds ↥U ↥(q '' U) (interiorMap q U)
    (Subtype.val ⁻¹' A) hp hs d.cover d.caps
  apply BetaSphereBridge.splice_relative q U A hc.proper hc.surjective
    hc.open_source hc.open_target hc.saturated hc.regular_complement
  intro η hη hpη
  exact hrel η hη hpη

/-- Literal frozen beta recognition from named model, interior/collar, and
cofinal capped-layer inputs. No actual cap/end geometry is asserted. -/
theorem actualBetaRecognition_of_layers
    {L : FiniteBranchingPlumbingTower.LevelTree} {D : PlacementContract.SBDefiningData L}
    (B : ActualBetaDesign.BetaPresentation D) {Y : Type} [MetricSpace Y]
    (r : B.Space ≃ₜ Y) (X : Type) [MetricSpace X] (m : X ≃ₜ D.Retained)
    (q : C(X,Y)) (model_eq : ∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x))
    (hc : InteriorConditions q (m ⁻¹' B.Interior))
    (layers : InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar)) :
    ActualBetaDesign.actualBetaRecognitionTarget B r := by
  have heq : (ActualBetaDesign.realizedBetaMap B r : D.Retained → Y) = q ∘ m.symm := by
    funext x
    simpa using (model_eq (m.symm x)).symm
  constructor
  · rw [heq]
    exact hc.proper.comp m.symm.isProperMap
  · have hrel := interior_layer_localization q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar) hc layers
    intro η hη hp
    obtain ⟨h,he,hfix⟩ := hrel (η ∘ m) (hη.comp m.continuous) (fun x => hp (m x))
    refine ⟨m.symm.trans h,fun x => ?_,fun x hx => ?_⟩
    · simpa [Function.comp_def,model_eq] using he (m.symm x)
    · simpa [model_eq] using hfix (m.symm x) (by simpa using hx)
end Poincare4D.BetaLocalization
