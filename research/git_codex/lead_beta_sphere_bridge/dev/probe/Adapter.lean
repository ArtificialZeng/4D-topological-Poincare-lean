import BetaSphereBridge

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaSphereBridge
universe u v s t

/-- Transport the conditional bridge to the literal frozen beta recognition
formula. m is a metrization/model comparison of the SAME retained space, not
an identification of that space with its quotient. -/
theorem beta_recognition_of_compact_core
    {L : FiniteBranchingPlumbingTower.LevelTree} {D : PlacementContract.SBDefiningData L}
    (B : ActualBetaDesign.BetaPresentation D) {Y : Type v} [MetricSpace Y]
    (r : B.Space ≃ₜ Y) (X : Type u) [MetricSpace X] (m : X ≃ₜ D.Retained)
    (q : C(X,Y)) (hq : ∀ x, q x = ActualBetaDesign.realizedBetaMap B r (m x))
    (U : Set X) (hproper : IsProperMap q) (hsur : Function.Surjective q)
    (hU : IsOpen U) (hV : IsOpen (q '' U)) (hsat : q ⁻¹' (q '' U) = U)
    (hsingle : ∀ x, x ∉ U → ∀ z, q z = q x → z = x)
    (S : Type s) (T : Type t) [MetricSpace S] [CompactSpace S]
    [MetricSpace T] [CompactSpace T]
    (d : CompactCoreData q U (m ⁻¹' range B.collar) S T)
    (happ : UniformRelative d.f d.C) : ActualBetaDesign.actualBetaRecognitionTarget B r := by
  have heq : (ActualBetaDesign.realizedBetaMap B r : D.Retained → Y) = q ∘ m.symm := by
    funext x
    simpa using (hq (m.symm x)).symm
  constructor
  · rw [heq]
    exact hproper.comp m.symm.isProperMap
  · have hrel := compactCoreBridge_holds X Y q U (m ⁻¹' range B.collar)
      hproper hsur hU hV hsat hsingle S T d happ
    intro η hη hp
    obtain ⟨h,he,hfix⟩ := hrel (η ∘ m) (hη.comp m.continuous) (fun x => hp (m x))
    refine ⟨m.symm.trans h,fun x => ?_,fun x hx => ?_⟩
    · have hh := he (m.symm x)
      simpa [Function.comp_def,hq] using hh
    · have hh := hfix (m.symm x) (by simpa using hx)
      simpa [hq] using hh
end Poincare4D.BetaSphereBridge
