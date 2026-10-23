import ActualFlowCollarTarget
import TopologicalCollarCore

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

/-- A genuine topological level isotopy is realized in the SAME CappedCylinder,
through precisely B's original flow, preserving g and both physical ends. -/
theorem actualFlowCollarExtensionTarget_holds : actualFlowCollarExtensionTarget := by
  intro P _ _ _ _ U g hg lo hi R B s hs a b ha hb
  let _ := bandLevelChartedSpace R hg s hs
  intro hmid K hK hKends Ψ hΨ0 hΨ hΨi hΨfix
  let O := collarOpen hg a b
  let F := (flowCollar B s hs a b ha hb).toHomeomorph
  obtain ⟨sm, sp, χ, H, hL⟩ :=
    topologicalCollarExtensionTarget_holds O F s hmid K hK Ψ hΨ0 hΨ hΨi hΨfix
  have hLsave := hL
  obtain ⟨_, _, _, _, _, _, _, hplateau, _, _, _, hform, hformi, _, _, hSO, hfix, _, _, _⟩ := hL
  have hFg : ∀ p : collarInterval a b × FullLevel U g s, g (F p).val = p.1.val :=
    fun p => flowCollar_height B hs ha hb _ p.1.property p.2
  have hFsurj : ∀ y (hy : y ∈ O), (F (F.symm ⟨y, hy⟩)).val = y :=
    fun y hy => congrArg Subtype.val (F.apply_symm_apply ⟨y, hy⟩)
  have hheight : ∀ t y, g (H t y) = g y ∧ g ((H t).symm y) = g y := by
    intro t y
    by_cases hy : y ∈ O
    · have e := hform t (F.symm ⟨y, hy⟩)
      have ei := hformi t (F.symm ⟨y, hy⟩)
      rw [hFsurj y hy] at e ei
      constructor
      · rw [e, hFg]
        rfl
      · rw [ei, hFg]
        rfl
    · obtain ⟨e, ei⟩ := hfix t y (fun hyS => hy (hSO hyS))
      exact ⟨congrArg g e, congrArg g ei⟩
  have hSends : ∀ y ∈ support O F sm sp K,
      y ∉ range (bottom (U : Set P)) ∧ y ∉ range (top (U : Set P)) := by
    rintro y ⟨p, ⟨_, hp⟩, rfl⟩
    have he := hKends p.2 hp
    have hflow := B.dynamics.ends p.2.val (s - p.1.val)
    exact ⟨fun h => he.1 (hflow.1.mp h), fun h => he.2 (hflow.2.mp h)⟩
  have hends : ∀ t y, y ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
      H t y = y ∧ (H t).symm y = y := by
    intro t y hy
    apply hfix t y
    intro hyS
    rcases hy with hbot | htop
    · exact (hSends y hyS).1 hbot
    · exact (hSends y hyS).2 htop
  have hχs : χ s = 1 := by
    obtain ⟨im, ip, _, him, hip, _, hone⟩ := hplateau
    exact hone s ⟨him.le, hip.le⟩
  have hFcenter : ∀ x : FullLevel U g s, (F (⟨s, hmid⟩, x)).val = x.val := by
    intro x
    change B.dynamics.flow x.val (s - s) = x.val
    rw [sub_self, B.dynamics.zero]
  have hcenter : ∀ t (x : FullLevel U g s), H t x.val = (Ψ t x).val ∧
      (H t).symm x.val = ((Ψ t).symm x).val := by
    intro t x
    have e := hform t (⟨s, hmid⟩, x)
    have ei := hformi t (⟨s, hmid⟩, x)
    dsimp only at e ei
    rw [hFcenter, hχs, mul_one, hFcenter] at e ei
    exact ⟨e, ei⟩
  refine ⟨sm, sp, χ, H, hLsave, hheight, hends, hcenter, ?_⟩
  intro t p
  exact hform t p

end Poincare4D.ActualTopologicalCollarExtension
