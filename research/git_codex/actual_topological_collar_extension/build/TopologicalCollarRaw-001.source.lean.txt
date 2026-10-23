import ActualFlowCollarCore

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualTopologicalCollarExtension
open Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport
open Poincare4D.RegularLevelSmoothTransport Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualRegularCollarIsotopyExtension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem actual_topological_collar_extension :
  ∀ {W X : Type} [TopologicalSpace W] [TopologicalSpace X] [T2Space W]
    {a b : ℝ} (O : Opens W) (F : (collarInterval a b × X) ≃ₜ O)
    (s : ℝ), s ∈ Ioo a b →
    ∀ K : Set X, IsCompact K → ∀ Ψ : ℝ → X ≃ₜ X,
    Ψ 0 = Homeomorph.refl X →
    Continuous (fun z : ℝ × X => Ψ z.1 z.2) →
    Continuous (fun z : ℝ × X => (Ψ z.1).symm z.2) →
    (∀ t x, x ∉ K → Ψ t x = x) →
    ∃ (sm sp : ℝ) (χ : ℝ → ℝ) (H : ℝ → W ≃ₜ W),
      extensionLaws O F s K Ψ sm sp χ H :=
  topologicalCollarExtensionTarget_holds

theorem actual_original_flow_collar_extension :
  ∀ {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
    {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {lo hi : ℝ}
    {R : RegularBand U g lo hi} (B : SmoothTransportFamily U g hg lo hi R)
    (s : ℝ) (hs : s ∈ Icc lo hi) (a b : ℝ) (ha : lo ≤ a) (hb : b ≤ hi),
    letI := bandLevelChartedSpace R hg s hs
    s ∈ Ioo a b → ∀ K : Set (FullLevel U g s), IsCompact K →
    (∀ x ∈ K, x.val ∉ range (bottom (U : Set P)) ∧ x.val ∉ range (top (U : Set P))) →
    ∀ Ψ : ℝ → (FullLevel U g s ≃ₜ FullLevel U g s), Ψ 0 = Homeomorph.refl _ →
    Continuous (fun z : ℝ × FullLevel U g s => Ψ z.1 z.2) →
    Continuous (fun z : ℝ × FullLevel U g s => (Ψ z.1).symm z.2) →
    (∀ t x, x ∉ K → Ψ t x = x) →
    ∃ (sm sp : ℝ) (χ : ℝ → ℝ)
      (H : ℝ → (CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P))),
      extensionLaws (collarOpen hg a b) (flowCollar B s hs a b ha hb).toHomeomorph
        s K Ψ sm sp χ H ∧
      (∀ t y, g (H t y) = g y ∧ g ((H t).symm y) = g y) ∧
      (∀ t y, y ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
        H t y = y ∧ (H t).symm y = y) ∧
      (∀ t (x : FullLevel U g s), H t x.val = (Ψ t x).val ∧
        (H t).symm x.val = ((Ψ t).symm x).val) ∧
      (∀ t (p : collarInterval a b × FullLevel U g s),
        H t (B.dynamics.flow p.2.val (s - p.1.val)) =
          B.dynamics.flow (Ψ (t * χ p.1.val) p.2).val (s - p.1.val)) :=
  actualFlowCollarExtensionTarget_holds

end Poincare4D.ActualTopologicalCollarExtension
