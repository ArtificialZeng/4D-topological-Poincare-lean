import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_RoomsAndBudgets4D
import Submission.P4D.OAI.DifferentialTopology.Handles.StackTowers

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 2A: 6-Level Tower Decomposition & `(-)`-Side Stage-6 Replacement

Genuine structural & surgical operations on positive-genus 6-level OAI towers (`p1bSixLevelBodyPattern`):
1. **Explicit 6-Level Tower Unpacking (`SixLevelTowerDecomp`, `p1bStep3_unpack_sixLevel`)**:
   Extracts all five positive-genus `.uncapped` surface stages `r₁..r₅` and the Stage-6
   `.partiallyCapped` disc stages `r₆`, with exact `(+)/(-)` classification on Stage-2 outlets
   (`i₂.1.2 = .first` vs `.second`) and exact terminal equivalence `terminalToSigma`.
2. **Admissible Stage-6 Rebuilding (`SixLevelTowerDecomp.rebuildTower_admissible`)**:
   Rebuilds a 6-level tower with any replacement Stage-6 family whose interiors avoid `body5Support`
   and are pairwise disjoint, preserving admissibility, `p1bSixLevelBodyPattern`,
   `AllUncappedNonempty`, and `attachingBoundary`.
3. **`(-)`-Side Stage-6 Surgical Replacement (`p1bStep3_replace_minus_stage6`)**:
   Replaces ONLY the `(-)`-side Stage-6 `.partiallyCapped` stages of `T6 : P1BDirectRerootedSixLevel`
   inside pairwise-disjoint open boxes in `T6.W` (preserving Stages `1..5`, `(+)`-side Stage `6`,
   `W`, `Φ`, `L`, `collar`, `product_eq`, `old_inner_far`, `base_clear`, `image_sub`, and
   `AllUncappedNonempty`), while keeping `(+)`-side terminals, `D_o`, and `U_mod` verbatim.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Explicit 6-Level Tower Decomposition & `(+)/(-)` Splitting -/

section SixLevelDecomp

/-- Swap `.first ↔ .second` on OAI's `TorusFactor`. -/
def p1bStep3_swapFactor : TorusFactor → TorusFactor
  | .first => .second
  | .second => .first

@[simp] lemma p1bStep3_swapFactor_first : p1bStep3_swapFactor .first = .second := rfl
@[simp] lemma p1bStep3_swapFactor_second : p1bStep3_swapFactor .second = .first := rfl
@[simp] lemma p1bStep3_swapFactor_invol (u : TorusFactor) :
    p1bStep3_swapFactor (p1bStep3_swapFactor u) = u := by cases u <;> rfl
lemma p1bStep3_swapFactor_ne (u : TorusFactor) : p1bStep3_swapFactor u ≠ u := by cases u <;> decide

/-- Explicit decomposition of a 6-level positive-genus OAI tower (`p1bSixLevelBodyPattern`). -/
structure SixLevelTowerDecomp (T : Tower) where
  r₁ : TowerStage .uncapped
  h₁ : r₁.Outlet → Tower
  eq₁ : T = Tower.attach r₁ h₁
  ne₁ : Nonempty r₁.surface.sites.sites
  r₂ : r₁.Outlet → TowerStage .uncapped
  h₂ : ∀ i₁, (r₂ i₁).Outlet → Tower
  eq₂ : ∀ i₁, h₁ i₁ = Tower.attach (r₂ i₁) (h₂ i₁)
  ne₂ : ∀ i₁, Nonempty (r₂ i₁).surface.sites.sites
  r₃ : ∀ i₁, (r₂ i₁).Outlet → TowerStage .uncapped
  h₃ : ∀ i₁ i₂, (r₃ i₁ i₂).Outlet → Tower
  eq₃ : ∀ i₁ i₂, h₂ i₁ i₂ = Tower.attach (r₃ i₁ i₂) (h₃ i₁ i₂)
  ne₃ : ∀ i₁ i₂, Nonempty (r₃ i₁ i₂).surface.sites.sites
  r₄ : ∀ i₁ i₂, (r₃ i₁ i₂).Outlet → TowerStage .uncapped
  h₄ : ∀ i₁ i₂ i₃, (r₄ i₁ i₂ i₃).Outlet → Tower
  eq₄ : ∀ i₁ i₂ i₃, h₃ i₁ i₂ i₃ = Tower.attach (r₄ i₁ i₂ i₃) (h₄ i₁ i₂ i₃)
  ne₄ : ∀ i₁ i₂ i₃, Nonempty (r₄ i₁ i₂ i₃).surface.sites.sites
  r₅ : ∀ i₁ i₂ i₃, (r₄ i₁ i₂ i₃).Outlet → TowerStage .uncapped
  h₅ : ∀ i₁ i₂ i₃ i₄, (r₅ i₁ i₂ i₃ i₄).Outlet → Tower
  eq₅ : ∀ i₁ i₂ i₃ i₄, h₄ i₁ i₂ i₃ i₄ = Tower.attach (r₅ i₁ i₂ i₃ i₄) (h₅ i₁ i₂ i₃ i₄)
  ne₅ : ∀ i₁ i₂ i₃ i₄, Nonempty (r₅ i₁ i₂ i₃ i₄).surface.sites.sites
  r₆ : ∀ i₁ i₂ i₃ i₄, (r₅ i₁ i₂ i₃ i₄).Outlet → TowerStage .partiallyCapped
  h₆ : ∀ i₁ i₂ i₃ i₄ i₅, (r₆ i₁ i₂ i₃ i₄ i₅).Outlet → Tower
  eq₆ : ∀ i₁ i₂ i₃ i₄ i₅, h₅ i₁ i₂ i₃ i₄ i₅ = Tower.attach (r₆ i₁ i₂ i₃ i₄ i₅) (h₆ i₁ i₂ i₃ i₄ i₅)
  leaf₆ : ∀ i₁ i₂ i₃ i₄ i₅ i₆,
    h₆ i₁ i₂ i₃ i₄ i₅ i₆ = Tower.terminal (h₆ i₁ i₂ i₃ i₄ i₅ i₆).attachingBoundary

/-- Stage-5 outlet index type of a decomposed 6-level tower. -/
abbrev SixLevelTowerDecomp.Stage5Idx {T : Tower} (dec : SixLevelTowerDecomp T) : Type :=
  Σ (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet), (dec.r₅ i₁ i₂ i₃ i₄).Outlet

/-- `(+)` vs `(-)` side classification on Stage-2 outlets (`i₂.1.2 = .first` is `(+)`). -/
def SixLevelTowerDecomp.isPlus2 {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} (i₂ : (dec.r₂ i₁).Outlet) : Bool :=
  match i₂.1.2 with
  | .first => true
  | .second => false

/-- `(+)` vs `(-)` side classification on Stage-5 outlets. -/
def SixLevelTowerDecomp.isPlus5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) : Bool :=
  dec.isPlus2 j.2.1

/-- The Stage-6 `.partiallyCapped` stage attached at Stage-5 outlet `j`. -/
abbrev SixLevelTowerDecomp.stage6 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) : TowerStage .partiallyCapped :=
  dec.r₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

/-- The Stage-5 outgoing `FramedCircle` at Stage-5 outlet `j`. -/
def SixLevelTowerDecomp.stage5OutletCircle {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) : FramedCircle :=
  (dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).outletCircle j.2.2.2.2

/-- Reconstruct a 6-level tower from its 5 uncapped stages and an arbitrary Stage-6 family `r₆'`. -/
def SixLevelTowerDecomp.rebuildTower {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) : Tower :=
  Tower.attach dec.r₁ fun i₁ =>
    Tower.attach (dec.r₂ i₁) fun i₂ =>
      Tower.attach (dec.r₃ i₁ i₂) fun i₃ =>
        Tower.attach (dec.r₄ i₁ i₂ i₃) fun i₄ =>
          Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
            Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)

/-- Canonical Stage-1..5 body support (excluding all Stage-6 interiors). -/
def SixLevelTowerDecomp.body5Support {T : Tower} (dec : SixLevelTowerDecomp T) :
    Set complexTwoSpace :=
  dec.r₁.support ∪
    (⋃ i₁, (dec.r₂ i₁).support) ∪
    (⋃ i₁, ⋃ i₂, (dec.r₃ i₁ i₂).support) ∪
    (⋃ i₁, ⋃ i₂, ⋃ i₃, (dec.r₄ i₁ i₂ i₃).support) ∪
    (⋃ i₁, ⋃ i₂, ⋃ i₃, ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).support)

/-- Unpack any positive-genus 6-level tower into `SixLevelTowerDecomp T`. -/
def p1bStep3_unpack_sixLevel {T : Tower}
    (hl : T.HasLevels p1bSixLevelBodyPattern) (hne : AllUncappedNonempty T) :
    SixLevelTowerDecomp T := by
  classical
  have h1 := Tower.exists_attachment_of_depth_cons hl
  let r₁ := Classical.choose h1; let h₁ := Classical.choose (Classical.choose_spec h1)
  have heq₁ : T = Tower.attach r₁ h₁ := (Classical.choose_spec (Classical.choose_spec h1)).1
  have hl₁ := (Classical.choose_spec (Classical.choose_spec h1)).2
  have hne₁ : AllUncappedNonempty (Tower.attach r₁ h₁) := heq₁ ▸ hne
  have h2 (i₁) := Tower.exists_attachment_of_depth_cons (hl₁ i₁)
  let r₂ (i₁) := Classical.choose (h2 i₁); let h₂ (i₁) := Classical.choose (Classical.choose_spec (h2 i₁))
  have heq₂ (i₁) : h₁ i₁ = Tower.attach (r₂ i₁) (h₂ i₁) := (Classical.choose_spec (Classical.choose_spec (h2 i₁))).1
  have hl₂ (i₁ i₂) := (Classical.choose_spec (Classical.choose_spec (h2 i₁))).2 i₂
  have hne₂ (i₁) : AllUncappedNonempty (Tower.attach (r₂ i₁) (h₂ i₁)) := heq₂ i₁ ▸ hne₁.2 i₁
  have h3 (i₁ i₂) := Tower.exists_attachment_of_depth_cons (hl₂ i₁ i₂)
  let r₃ (i₁ i₂) := Classical.choose (h3 i₁ i₂); let h₃ (i₁ i₂) := Classical.choose (Classical.choose_spec (h3 i₁ i₂))
  have heq₃ (i₁ i₂) : h₂ i₁ i₂ = Tower.attach (r₃ i₁ i₂) (h₃ i₁ i₂) := (Classical.choose_spec (Classical.choose_spec (h3 i₁ i₂))).1
  have hl₃ (i₁ i₂ i₃) := (Classical.choose_spec (Classical.choose_spec (h3 i₁ i₂))).2 i₃
  have hne₃ (i₁ i₂) : AllUncappedNonempty (Tower.attach (r₃ i₁ i₂) (h₃ i₁ i₂)) := heq₃ i₁ i₂ ▸ (hne₂ i₁).2 i₂
  have h4 (i₁ i₂ i₃) := Tower.exists_attachment_of_depth_cons (hl₃ i₁ i₂ i₃)
  let r₄ (i₁ i₂ i₃) := Classical.choose (h4 i₁ i₂ i₃); let h₄ (i₁ i₂ i₃) := Classical.choose (Classical.choose_spec (h4 i₁ i₂ i₃))
  have heq₄ (i₁ i₂ i₃) : h₃ i₁ i₂ i₃ = Tower.attach (r₄ i₁ i₂ i₃) (h₄ i₁ i₂ i₃) := (Classical.choose_spec (Classical.choose_spec (h4 i₁ i₂ i₃))).1
  have hl₄ (i₁ i₂ i₃ i₄) := (Classical.choose_spec (Classical.choose_spec (h4 i₁ i₂ i₃))).2 i₄
  have hne₄ (i₁ i₂ i₃) : AllUncappedNonempty (Tower.attach (r₄ i₁ i₂ i₃) (h₄ i₁ i₂ i₃)) := heq₄ i₁ i₂ i₃ ▸ (hne₃ i₁ i₂).2 i₃
  have h5 (i₁ i₂ i₃ i₄) := Tower.exists_attachment_of_depth_cons (hl₄ i₁ i₂ i₃ i₄)
  let r₅ (i₁ i₂ i₃ i₄) := Classical.choose (h5 i₁ i₂ i₃ i₄); let h₅ (i₁ i₂ i₃ i₄) := Classical.choose (Classical.choose_spec (h5 i₁ i₂ i₃ i₄))
  have heq₅ (i₁ i₂ i₃ i₄) : h₄ i₁ i₂ i₃ i₄ = Tower.attach (r₅ i₁ i₂ i₃ i₄) (h₅ i₁ i₂ i₃ i₄) := (Classical.choose_spec (Classical.choose_spec (h5 i₁ i₂ i₃ i₄))).1
  have hl₅ (i₁ i₂ i₃ i₄ i₅) := (Classical.choose_spec (Classical.choose_spec (h5 i₁ i₂ i₃ i₄))).2 i₅
  have hne₅ (i₁ i₂ i₃ i₄) : AllUncappedNonempty (Tower.attach (r₅ i₁ i₂ i₃ i₄) (h₅ i₁ i₂ i₃ i₄)) := heq₅ i₁ i₂ i₃ i₄ ▸ (hne₄ i₁ i₂ i₃).2 i₄
  have h6 (i₁ i₂ i₃ i₄ i₅) := Tower.exists_attachment_of_depth_cons (hl₅ i₁ i₂ i₃ i₄ i₅)
  let r₆ (i₁ i₂ i₃ i₄ i₅) := Classical.choose (h6 i₁ i₂ i₃ i₄ i₅); let h₆ (i₁ i₂ i₃ i₄ i₅) := Classical.choose (Classical.choose_spec (h6 i₁ i₂ i₃ i₄ i₅))
  have heq₆ (i₁ i₂ i₃ i₄ i₅) : h₅ i₁ i₂ i₃ i₄ i₅ = Tower.attach (r₆ i₁ i₂ i₃ i₄ i₅) (h₆ i₁ i₂ i₃ i₄ i₅) := (Classical.choose_spec (Classical.choose_spec (h6 i₁ i₂ i₃ i₄ i₅))).1
  have hl₆ (i₁ i₂ i₃ i₄ i₅ i₆) := (Classical.choose_spec (Classical.choose_spec (h6 i₁ i₂ i₃ i₄ i₅))).2 i₆
  exact {
    r₁, h₁, eq₁ := heq₁, ne₁ := hne₁.1, r₂, h₂, eq₂ := heq₂, ne₂ := fun i₁ => (hne₂ i₁).1,
    r₃, h₃, eq₃ := heq₃, ne₃ := fun i₁ i₂ => (hne₃ i₁ i₂).1, r₄, h₄, eq₄ := heq₄, ne₄ := fun i₁ i₂ i₃ => (hne₄ i₁ i₂ i₃).1,
    r₅, h₅, eq₅ := heq₅, ne₅ := fun i₁ i₂ i₃ i₄ => (hne₅ i₁ i₂ i₃ i₄).1, r₆, h₆, eq₆ := heq₆,
    leaf₆ := fun i₁ i₂ i₃ i₄ i₅ i₆ => Tower.eq_leaf_of_depth_nil (hl₆ i₁ i₂ i₃ i₄ i₅ i₆) }

private def eqTermEquiv {T₁ T₂ : Tower} (e : T₁ = T₂) : T₁.Terminal ≃ T₂.Terminal :=
  Equiv.cast (congrArg Tower.Terminal e)

private lemma eqTermEquiv_attach_symm_bdy {T : Tower} {s : StageType} {r : TowerStage s}
    {h : r.Outlet → Tower} (e : T = Tower.attach r h) (i : r.Outlet) (u : (h i).Terminal) :
    T.terminalBoundary ((eqTermEquiv e).symm (⟨i, u⟩ : (Tower.attach r h).Terminal)) =
      (h i).terminalBoundary u := by
  cases e; rfl

private def leafUnitEquiv {T : Tower} {g : FramedCircle} (e : T = Tower.terminal g) :
    T.Terminal ≃ Unit :=
  eqTermEquiv e

private lemma leafUnitEquiv_symm_bdy {T : Tower} {g : FramedCircle} (e : T = Tower.terminal g) :
    T.terminalBoundary ((leafUnitEquiv e).symm ()) = g := by
  cases e; rfl

/-- Inverse map from `(j : dec.Stage5Idx) × (dec.stage6 j).Outlet` to `T.Terminal`. -/
def SixLevelTowerDecomp.terminalFromSigma {T : Tower} (dec : SixLevelTowerDecomp T)
    (s : Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet) : T.Terminal :=
  (eqTermEquiv dec.eq₁).symm ⟨s.1.1,
    (eqTermEquiv (dec.eq₂ s.1.1)).symm ⟨s.1.2.1,
      (eqTermEquiv (dec.eq₃ s.1.1 s.1.2.1)).symm ⟨s.1.2.2.1,
        (eqTermEquiv (dec.eq₄ s.1.1 s.1.2.1 s.1.2.2.1)).symm ⟨s.1.2.2.2.1,
          (eqTermEquiv (dec.eq₅ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1)).symm ⟨s.1.2.2.2.2,
            (eqTermEquiv (dec.eq₆ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2)).symm
              ⟨s.2, (leafUnitEquiv (dec.leaf₆ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2)).symm ()⟩⟩⟩⟩⟩⟩

/-- Every `T.Terminal` maps cleanly to `(j : dec.Stage5Idx) × (dec.stage6 j).Outlet`. -/
def SixLevelTowerDecomp.terminalToSigma {T : Tower} (dec : SixLevelTowerDecomp T) :
    T.Terminal ≃ Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet :=
  (eqTermEquiv dec.eq₁).trans <|
  (Equiv.sigmaCongrRight fun i₁ => eqTermEquiv (dec.eq₂ i₁)).trans <|
  (Equiv.sigmaCongrRight fun i₁ => Equiv.sigmaCongrRight fun i₂ => eqTermEquiv (dec.eq₃ i₁ i₂)).trans <|
  (Equiv.sigmaCongrRight fun i₁ => Equiv.sigmaCongrRight fun i₂ =>
    Equiv.sigmaCongrRight fun i₃ => eqTermEquiv (dec.eq₄ i₁ i₂ i₃)).trans <|
  (Equiv.sigmaCongrRight fun i₁ => Equiv.sigmaCongrRight fun i₂ =>
    Equiv.sigmaCongrRight fun i₃ => Equiv.sigmaCongrRight fun i₄ => eqTermEquiv (dec.eq₅ i₁ i₂ i₃ i₄)).trans <|
  (Equiv.sigmaCongrRight fun i₁ => Equiv.sigmaCongrRight fun i₂ =>
    Equiv.sigmaCongrRight fun i₃ => Equiv.sigmaCongrRight fun i₄ =>
      Equiv.sigmaCongrRight fun i₅ => eqTermEquiv (dec.eq₆ i₁ i₂ i₃ i₄ i₅)).trans
  { toFun := fun t => ⟨⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩, t.2.2.2.2.2.1⟩
    invFun := fun s =>
      ⟨s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, s.2,
        (leafUnitEquiv (dec.leaf₆ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1 s.1.2.2.2.2 s.2)).symm ()⟩
    left_inv := fun ⟨i₁, i₂, i₃, i₄, i₅, i₆, u⟩ => by
      have : Subsingleton (dec.h₆ i₁ i₂ i₃ i₄ i₅ i₆).Terminal :=
        (leafUnitEquiv (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ i₆)).subsingleton
      have hu : (leafUnitEquiv (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ i₆)).symm () = u := Subsingleton.elim _ _
      dsimp only; rw [hu]
    right_inv := fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl }

/-- Exact boundary circle of a terminal extracted via `terminalToSigma.symm`. -/
lemma SixLevelTowerDecomp.terminalBoundary_symm {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) (o : (dec.stage6 j).Outlet) :
    T.terminalBoundary (dec.terminalToSigma.symm ⟨j, o⟩) =
      (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 o).attachingBoundary := by
  change T.terminalBoundary (dec.terminalFromSigma ⟨j, o⟩) = _
  dsimp only [terminalFromSigma]
  exact (eqTermEquiv_attach_symm_bdy dec.eq₁ _ _).trans <|
    (eqTermEquiv_attach_symm_bdy (dec.eq₂ _) _ _).trans <|
    (eqTermEquiv_attach_symm_bdy (dec.eq₃ _ _) _ _).trans <|
    (eqTermEquiv_attach_symm_bdy (dec.eq₄ _ _ _) _ _).trans <|
    (eqTermEquiv_attach_symm_bdy (dec.eq₅ _ _ _ _) _ _).trans <|
    (eqTermEquiv_attach_symm_bdy (dec.eq₆ _ _ _ _ _) _ _).trans
      (leafUnitEquiv_symm_bdy (dec.leaf₆ _ _ _ _ _ _))

/-- `(+)` vs `(-)` side classification on `T.Terminal`. -/
def SixLevelTowerDecomp.isPlusTerminal {T : Tower} (dec : SixLevelTowerDecomp T)
    (t : T.Terminal) : Bool :=
  dec.isPlus5 (dec.terminalToSigma t).1

/-- `Stage5Idx` is always `Finite`. -/
lemma SixLevelTowerDecomp.finite_stage5Idx {T : Tower} (dec : SixLevelTowerDecomp T) :
    Finite dec.Stage5Idx := by
  have : Finite dec.r₁.Outlet := inferInstance
  have : ∀ i₁, Finite (dec.r₂ i₁).Outlet := fun _ => inferInstance
  have : ∀ i₁ i₂, Finite (dec.r₃ i₁ i₂).Outlet := fun _ _ => inferInstance
  have : ∀ i₁ i₂ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ _ _ => inferInstance
  have : ∀ i₁ i₂ i₃ i₄, Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := fun _ _ _ _ => inferInstance
  infer_instance

lemma SixLevelTowerDecomp.body5Support_subset {T : Tower} (dec : SixLevelTowerDecomp T) :
    dec.body5Support ⊆ T.support := by
  have hT_eq : T.support = (Tower.attach dec.r₁ dec.h₁).support := congrArg Tower.support dec.eq₁
  have c1 (i₁) : (dec.h₁ i₁).support ⊆ T.support := hT_eq ▸ Tower.child_subset _ i₁
  have c2 (i₁ i₂) : (dec.h₂ i₁ i₂).support ⊆ T.support :=
    (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂).trans (c1 i₁)
  have c3 (i₁ i₂ i₃) : (dec.h₃ i₁ i₂ i₃).support ⊆ T.support :=
    (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃).trans (c2 i₁ i₂)
  have c4 (i₁ i₂ i₃ i₄) : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T.support :=
    (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄).trans (c3 i₁ i₂ i₃)
  unfold SixLevelTowerDecomp.body5Support
  exact union_subset (union_subset (union_subset (union_subset (hT_eq ▸ Tower.stage _)
    (iUnion_subset fun i₁ => (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _).trans (c1 i₁)))
    (iUnion_subset fun i₁ => iUnion_subset fun i₂ => (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _).trans (c2 i₁ i₂)))
    (iUnion_subset fun i₁ => iUnion_subset fun i₂ => iUnion_subset fun i₃ =>
      (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.stage _).trans (c3 i₁ i₂ i₃)))
    (iUnion_subset fun i₁ => iUnion_subset fun i₂ => iUnion_subset fun i₃ => iUnion_subset fun i₄ =>
      (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.stage _).trans (c4 i₁ i₂ i₃ i₄))

lemma SixLevelTowerDecomp.stage6_subset {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) : (dec.stage6 j).support ⊆ T.support := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  exact congrArg Tower.support dec.eq₁ ▸
    ((((((congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stage _).trans
      (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ i₅)).trans
      (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄)).trans
      (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃)).trans
      (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂)).trans (Tower.child_subset _ i₁))

lemma SixLevelTowerDecomp.rebuildTower_support {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) :
    (dec.rebuildTower r₆').support = dec.body5Support ∪ ⋃ j : dec.Stage5Idx, (r₆' j).support := by
  ext x; constructor
  · intro hx
    unfold rebuildTower at hx
    simp only [Tower.support, Tower.singleStage_W, mem_union, mem_iUnion] at hx
    rcases hx with h1 | ⟨i₁, h2 | ⟨i₂, h3 | ⟨i₃, h4 | ⟨i₄, h5 | ⟨i₅, h6⟩⟩⟩⟩⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, h2⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, h3⟩⟩))))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, h4⟩⟩⟩)))
    · exact Or.inl (Or.inr (mem_iUnion.mpr
        ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, h5⟩⟩⟩⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, h6⟩)
  · intro hx
    unfold rebuildTower
    simp only [Tower.support, Tower.singleStage_W, mem_union, mem_iUnion]
    rcases hx with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact Or.inl h1
    · obtain ⟨i₁, h2⟩ := mem_iUnion.mp h2
      exact Or.inr ⟨i₁, Or.inl h2⟩
    · obtain ⟨i₁, h3⟩ := mem_iUnion.mp h3; obtain ⟨i₂, h3⟩ := mem_iUnion.mp h3
      exact Or.inr ⟨i₁, Or.inr ⟨i₂, Or.inl h3⟩⟩
    · obtain ⟨i₁, h4⟩ := mem_iUnion.mp h4; obtain ⟨i₂, h4⟩ := mem_iUnion.mp h4; obtain ⟨i₃, h4⟩ := mem_iUnion.mp h4
      exact Or.inr ⟨i₁, Or.inr ⟨i₂, Or.inr ⟨i₃, Or.inl h4⟩⟩⟩
    · obtain ⟨i₁, h5⟩ := mem_iUnion.mp h5; obtain ⟨i₂, h5⟩ := mem_iUnion.mp h5
      obtain ⟨i₃, h5⟩ := mem_iUnion.mp h5; obtain ⟨i₄, h5⟩ := mem_iUnion.mp h5
      exact Or.inr ⟨i₁, Or.inr ⟨i₂, Or.inr ⟨i₃, Or.inr ⟨i₄, Or.inl h5⟩⟩⟩⟩
    · obtain ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, h6⟩ := mem_iUnion.mp h6
      exact Or.inr ⟨i₁, Or.inr ⟨i₂, Or.inr ⟨i₃, Or.inr ⟨i₄, Or.inr ⟨i₅, h6⟩⟩⟩⟩⟩

lemma SixLevelTowerDecomp.rebuildTower_hasLevels {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) :
    (dec.rebuildTower r₆').HasLevels p1bSixLevelBodyPattern :=
  ⟨_, rfl, fun _ => ⟨_, rfl, fun _ => ⟨_, rfl, fun _ =>
    ⟨_, rfl, fun _ => ⟨_, rfl, fun _ => ⟨[], rfl, fun _ => rfl⟩⟩⟩⟩⟩⟩

lemma SixLevelTowerDecomp.rebuildTower_uncappedNonempty {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) :
    AllUncappedNonempty (dec.rebuildTower r₆') :=
  ⟨dec.ne₁, fun i₁ => ⟨dec.ne₂ i₁, fun i₂ => ⟨dec.ne₃ i₁ i₂, fun i₃ =>
    ⟨dec.ne₄ i₁ i₂ i₃, fun i₄ => ⟨dec.ne₅ i₁ i₂ i₃ i₄, fun _ _ => trivial⟩⟩⟩⟩⟩

lemma SixLevelTowerDecomp.rebuildTower_attachingBoundary {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) :
    (dec.rebuildTower r₆').attachingBoundary = T.attachingBoundary :=
  (congrArg Tower.attachingBoundary dec.eq₁).symm

/-- Clean equivalence identifying `(dec.rebuildTower r₆').Terminal` with
`(j : dec.Stage5Idx) × (r₆' j).Outlet`. -/
def SixLevelTowerDecomp.rebuildTermEquiv {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) :
    (dec.rebuildTower r₆').Terminal ≃ Σ j : dec.Stage5Idx, (r₆' j).Outlet where
  toFun t' := ⟨⟨t'.1, t'.2.1, t'.2.2.1, t'.2.2.2.1, t'.2.2.2.2.1⟩, t'.2.2.2.2.2.1⟩
  invFun s := ⟨s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, s.2, ()⟩
  left_inv := fun ⟨_, _, _, _, _, _, ()⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _, _⟩, _⟩ => rfl

lemma SixLevelTowerDecomp.rebuildTerm_boundary {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) (t' : (dec.rebuildTower r₆').Terminal) :
    (dec.rebuildTower r₆').terminalBoundary t' =
      (r₆' (dec.rebuildTermEquiv r₆' t').1).outletCircle (dec.rebuildTermEquiv r₆' t').2 := rfl

private def outletCastEquiv {s₁ s₂ : TowerStage .partiallyCapped} (e : s₁ = s₂) :
    s₁.Outlet ≃ s₂.Outlet :=
  Equiv.cast (congrArg TowerStage.Outlet e)

private lemma outletCircle_outletCastEquiv {s₁ s₂ : TowerStage .partiallyCapped}
    (e : s₁ = s₂) (o : s₁.Outlet) :
    s₂.outletCircle (outletCastEquiv e o) = s₁.outletCircle o := by
  cases e; rfl

/-- Stage-6 replacement function overriding only `(-)`-side (`isPlus5 j = false`) Stage-6 stages. -/
def SixLevelTowerDecomp.replaceMinusStage6 {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (j : dec.Stage5Idx) : TowerStage .partiallyCapped :=
  if h : dec.isPlus5 j = false then r₆_new ⟨j, h⟩ else dec.stage6 j

private lemma SixLevelTowerDecomp.replaceMinusStage6_neg {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    {j : dec.Stage5Idx} (h : dec.isPlus5 j = false) :
    dec.replaceMinusStage6 r₆_new j = r₆_new ⟨j, h⟩ :=
  dite_eq_left h

private lemma SixLevelTowerDecomp.replaceMinusStage6_pos {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) :
    dec.replaceMinusStage6 r₆_new j = dec.stage6 j :=
  dite_eq_right h

/-- Admissibility of `rebuildTower` when every new Stage-6 interior lies inside pairwise-disjoint
sets disjoint from `body5Support` and matches its Stage-5 attaching circle germ. -/
theorem SixLevelTowerDecomp.rebuildTower_admissible {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (hgerm : ∀ j, SameBoundaryGerm (r₆' j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart)
    (hdisj_body : ∀ j, Disjoint (r₆' j).interiorSupport dec.body5Support)
    (hdisj_pw : Pairwise (fun j₁ j₂ => Disjoint (r₆' j₁).interiorSupport (r₆' j₂).interiorSupport)) :
    (dec.rebuildTower r₆').Admissible := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible :=
    dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  let t₅ (i₁ i₂ i₃ i₄) : Tower :=
    Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ => Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)
  let t₄ (i₁ i₂ i₃) : Tower := Tower.attach (dec.r₄ i₁ i₂ i₃) (t₅ i₁ i₂ i₃)
  let t₃ (i₁ i₂) : Tower := Tower.attach (dec.r₃ i₁ i₂) (t₄ i₁ i₂)
  let t₂ (i₁) : Tower := Tower.attach (dec.r₂ i₁) (t₃ i₁)
  have h5_sub (i₁ i₂ i₃ i₄) : (dec.r₅ i₁ i₂ i₃ i₄).support ⊆ dec.body5Support :=
    fun _ hx => Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, hx⟩⟩⟩⟩)
  have h4_sub (i₁ i₂ i₃) : (dec.r₄ i₁ i₂ i₃).support ⊆ dec.body5Support :=
    fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, hx⟩⟩⟩))
  have h3_sub (i₁ i₂) : (dec.r₃ i₁ i₂).support ⊆ dec.body5Support :=
    fun _ hx => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, hx⟩⟩)))
  have h2_sub (i₁) : (dec.r₂ i₁).support ⊆ dec.body5Support :=
    fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, hx⟩))))
  have h1_sub : dec.r₁.support ⊆ dec.body5Support :=
    fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have ht₅_adm (i₁ i₂ i₃ i₄) : (t₅ i₁ i₂ i₃ i₄).Admissible :=
    Tower.Admissible.make (fun _ => Tower.singleStage_ok _) (fun i₅ => hgerm ⟨i₁, i₂, i₃, i₄, i₅⟩)
      (fun i₅ => by
        rw [Tower.singleStage_interiorSupport]
        exact (hdisj_body ⟨i₁, i₂, i₃, i₄, i₅⟩).mono_right (h5_sub i₁ i₂ i₃ i₄))
      (fun a b hab => by
        dsimp only
        rw [Tower.singleStage_interiorSupport, Tower.singleStage_interiorSupport]
        exact hdisj_pw (fun h => hab (by cases h; rfl)))
  have ht₅_int (i₁ i₂ i₃ i₄) : (t₅ i₁ i₂ i₃ i₄).interiorSupport =
      (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport ∪ ⋃ i₅, (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport := by
    rw [(ht₅_adm i₁ i₂ i₃ i₄).interiorSupport_extend]; simp_rw [Tower.singleStage_interiorSupport]
  have hr₅_int_sub (i₁ i₂ i₃ i₄) : (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.stageInterior_subset _
  have ht₄_adm (i₁ i₂ i₃) : (t₄ i₁ i₂ i₃).Admissible := by
    refine Tower.Admissible.make (fun i₄ => ht₅_adm i₁ i₂ i₃ i₄)
      (fun i₄ => by have h := (ha₄ i₁ i₂ i₃).entry i₄; rw [dec.eq₅ i₁ i₂ i₃ i₄] at h; exact h)
      (fun i₄ => ?_) (fun a b hab => ?_)
    · rw [ht₅_int]
      exact Disjoint.union_left
        (((ha₄ i₁ i₂ i₃).interior_disjoint i₄).mono_left (hr₅_int_sub i₁ i₂ i₃ i₄))
        (disjoint_iUnion_left.mpr fun i₅ => (hdisj_body ⟨i₁, i₂, i₃, i₄, i₅⟩).mono_right (h4_sub i₁ i₂ i₃))
    · dsimp only; rw [ht₅_int, ht₅_int]
      exact Disjoint.union_left
        (Disjoint.union_right
          (((ha₄ i₁ i₂ i₃).apart hab).mono (hr₅_int_sub i₁ i₂ i₃ a) (hr₅_int_sub i₁ i₂ i₃ b))
          (disjoint_iUnion_right.mpr fun i₅ =>
            ((hdisj_body ⟨i₁, i₂, i₃, b, i₅⟩).mono_right ((dec.r₅ i₁ i₂ i₃ a).nostrict.trans (h5_sub i₁ i₂ i₃ a))).symm))
        (disjoint_iUnion_left.mpr fun i₅a => Disjoint.union_right
          ((hdisj_body ⟨i₁, i₂, i₃, a, i₅a⟩).mono_right ((dec.r₅ i₁ i₂ i₃ b).nostrict.trans (h5_sub i₁ i₂ i₃ b)))
          (disjoint_iUnion_right.mpr fun i₅b => hdisj_pw (fun h => hab (by cases h; rfl))))
  have ht₄_int (i₁ i₂ i₃) : (t₄ i₁ i₂ i₃).interiorSupport =
      ((dec.r₄ i₁ i₂ i₃).interiorSupport ∪ ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport) ∪
      ⋃ i₄, ⋃ i₅, (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport := by
    rw [(ht₄_adm i₁ i₂ i₃).interiorSupport_extend]; simp_rw [ht₅_int, iUnion_union_distrib, union_assoc]
  have ht₄_old (i₁ i₂ i₃) :
      (dec.r₄ i₁ i₂ i₃).interiorSupport ∪ ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport ⊆
        (dec.h₃ i₁ i₂ i₃).interiorSupport ∩ dec.body5Support :=
    union_subset
      (subset_inter (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ Tower.stageInterior_subset _)
        ((dec.r₄ i₁ i₂ i₃).nostrict.trans (h4_sub i₁ i₂ i₃)))
      (iUnion_subset fun i₄ => subset_inter
        ((hr₅_int_sub i₁ i₂ i₃ i₄).trans ((dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans
          (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (ha₄ i₁ i₂ i₃).inside i₄)))
        ((dec.r₅ i₁ i₂ i₃ i₄).nostrict.trans (h5_sub i₁ i₂ i₃ i₄)))
  have ht₃_adm (i₁ i₂) : (t₃ i₁ i₂).Admissible := by
    refine Tower.Admissible.make (fun i₃ => ht₄_adm i₁ i₂ i₃)
      (fun i₃ => by have h := (ha₃ i₁ i₂).entry i₃; rw [dec.eq₄ i₁ i₂ i₃] at h; exact h)
      (fun i₃ => ?_) (fun a b hab => ?_)
    · rw [ht₄_int]
      exact Disjoint.union_left
        (((ha₃ i₁ i₂).interior_disjoint i₃).mono_left ((ht₄_old i₁ i₂ i₃).trans inter_subset_left))
        (disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
          (hdisj_body ⟨i₁, i₂, i₃, i₄, i₅⟩).mono_right (h3_sub i₁ i₂))
    · dsimp only; rw [ht₄_int, ht₄_int]
      exact Disjoint.union_left
        (Disjoint.union_right
          (((ha₃ i₁ i₂).apart hab).mono ((ht₄_old i₁ i₂ a).trans inter_subset_left)
            ((ht₄_old i₁ i₂ b).trans inter_subset_left))
          (disjoint_iUnion_right.mpr fun i₄ => disjoint_iUnion_right.mpr fun i₅ =>
            ((hdisj_body ⟨i₁, i₂, b, i₄, i₅⟩).mono_right ((ht₄_old i₁ i₂ a).trans inter_subset_right)).symm))
        (disjoint_iUnion_left.mpr fun i₄a => disjoint_iUnion_left.mpr fun i₅a => Disjoint.union_right
          ((hdisj_body ⟨i₁, i₂, a, i₄a, i₅a⟩).mono_right ((ht₄_old i₁ i₂ b).trans inter_subset_right))
          (disjoint_iUnion_right.mpr fun i₄b => disjoint_iUnion_right.mpr fun i₅b =>
            hdisj_pw (fun h => hab (by cases h; rfl))))
  have ht₃_int (i₁ i₂) : (t₃ i₁ i₂).interiorSupport =
      ((dec.r₃ i₁ i₂).interiorSupport ∪ ⋃ i₃, ((dec.r₄ i₁ i₂ i₃).interiorSupport ∪
        ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport)) ∪
      ⋃ i₃, ⋃ i₄, ⋃ i₅, (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport := by
    rw [(ht₃_adm i₁ i₂).interiorSupport_extend]; simp_rw [ht₄_int, iUnion_union_distrib, union_assoc]
  have ht₃_old (i₁ i₂) :
      (dec.r₃ i₁ i₂).interiorSupport ∪ ⋃ i₃, ((dec.r₄ i₁ i₂ i₃).interiorSupport ∪
        ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport) ⊆
        (dec.h₂ i₁ i₂).interiorSupport ∩ dec.body5Support :=
    union_subset
      (subset_inter (congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ Tower.stageInterior_subset _)
        ((dec.r₃ i₁ i₂).nostrict.trans (h3_sub i₁ i₂)))
      (iUnion_subset fun i₃ => subset_inter
        (((ht₄_old i₁ i₂ i₃).trans inter_subset_left).trans
          ((dec.h₃ i₁ i₂ i₃).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (ha₃ i₁ i₂).inside i₃)))
        ((ht₄_old i₁ i₂ i₃).trans inter_subset_right))
  have ht₂_adm (i₁) : (t₂ i₁).Admissible := by
    refine Tower.Admissible.make (fun i₂ => ht₃_adm i₁ i₂)
      (fun i₂ => by have h := (ha₂ i₁).entry i₂; rw [dec.eq₃ i₁ i₂] at h; exact h)
      (fun i₂ => ?_) (fun a b hab => ?_)
    · rw [ht₃_int]
      exact Disjoint.union_left
        (((ha₂ i₁).interior_disjoint i₂).mono_left ((ht₃_old i₁ i₂).trans inter_subset_left))
        (disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
          (hdisj_body ⟨i₁, i₂, i₃, i₄, i₅⟩).mono_right (h2_sub i₁))
    · dsimp only; rw [ht₃_int, ht₃_int]
      exact Disjoint.union_left
        (Disjoint.union_right
          (((ha₂ i₁).apart hab).mono ((ht₃_old i₁ a).trans inter_subset_left)
            ((ht₃_old i₁ b).trans inter_subset_left))
          (disjoint_iUnion_right.mpr fun i₃ => disjoint_iUnion_right.mpr fun i₄ => disjoint_iUnion_right.mpr fun i₅ =>
            ((hdisj_body ⟨i₁, b, i₃, i₄, i₅⟩).mono_right ((ht₃_old i₁ a).trans inter_subset_right)).symm))
        (disjoint_iUnion_left.mpr fun i₃a => disjoint_iUnion_left.mpr fun i₄a => disjoint_iUnion_left.mpr fun i₅a =>
          Disjoint.union_right
            ((hdisj_body ⟨i₁, a, i₃a, i₄a, i₅a⟩).mono_right ((ht₃_old i₁ b).trans inter_subset_right))
            (disjoint_iUnion_right.mpr fun i₃b => disjoint_iUnion_right.mpr fun i₄b =>
              disjoint_iUnion_right.mpr fun i₅b => hdisj_pw (fun h => hab (by cases h; rfl))))
  have ht₂_int (i₁) : (t₂ i₁).interiorSupport =
      ((dec.r₂ i₁).interiorSupport ∪ ⋃ i₂, ((dec.r₃ i₁ i₂).interiorSupport ∪
        ⋃ i₃, ((dec.r₄ i₁ i₂ i₃).interiorSupport ∪ ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport))) ∪
      ⋃ i₂, ⋃ i₃, ⋃ i₄, ⋃ i₅, (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport := by
    rw [(ht₂_adm i₁).interiorSupport_extend]; simp_rw [ht₃_int, iUnion_union_distrib, union_assoc]
  have ht₂_old (i₁) :
      (dec.r₂ i₁).interiorSupport ∪ ⋃ i₂, ((dec.r₃ i₁ i₂).interiorSupport ∪
        ⋃ i₃, ((dec.r₄ i₁ i₂ i₃).interiorSupport ∪ ⋃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).interiorSupport)) ⊆
        (dec.h₁ i₁).interiorSupport ∩ dec.body5Support :=
    union_subset
      (subset_inter (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ Tower.stageInterior_subset _)
        ((dec.r₂ i₁).nostrict.trans (h2_sub i₁)))
      (iUnion_subset fun i₂ => subset_inter
        (((ht₃_old i₁ i₂).trans inter_subset_left).trans
          ((dec.h₂ i₁ i₂).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ (ha₂ i₁).inside i₂)))
        ((ht₃_old i₁ i₂).trans inter_subset_right))
  change (Tower.attach dec.r₁ t₂).Admissible
  refine Tower.Admissible.make ht₂_adm
    (fun i₁ => by have h := ha₁.entry i₁; rw [dec.eq₂ i₁] at h; exact h)
    (fun i₁ => ?_) (fun a b hab => ?_)
  · rw [ht₂_int]
    exact Disjoint.union_left
      ((ha₁.interior_disjoint i₁).mono_left ((ht₂_old i₁).trans inter_subset_left))
      (disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
        disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
          (hdisj_body ⟨i₁, i₂, i₃, i₄, i₅⟩).mono_right h1_sub)
  · dsimp only; rw [ht₂_int, ht₂_int]
    exact Disjoint.union_left
      (Disjoint.union_right
        ((ha₁.apart hab).mono ((ht₂_old a).trans inter_subset_left) ((ht₂_old b).trans inter_subset_left))
        (disjoint_iUnion_right.mpr fun i₂ => disjoint_iUnion_right.mpr fun i₃ =>
          disjoint_iUnion_right.mpr fun i₄ => disjoint_iUnion_right.mpr fun i₅ =>
            ((hdisj_body ⟨b, i₂, i₃, i₄, i₅⟩).mono_right ((ht₂_old a).trans inter_subset_right)).symm))
      (disjoint_iUnion_left.mpr fun i₂a => disjoint_iUnion_left.mpr fun i₃a =>
        disjoint_iUnion_left.mpr fun i₄a => disjoint_iUnion_left.mpr fun i₅a => Disjoint.union_right
          ((hdisj_body ⟨a, i₂a, i₃a, i₄a, i₅a⟩).mono_right ((ht₂_old b).trans inter_subset_right))
          (disjoint_iUnion_right.mpr fun i₂b => disjoint_iUnion_right.mpr fun i₃b =>
            disjoint_iUnion_right.mpr fun i₄b => disjoint_iUnion_right.mpr fun i₅b =>
              hdisj_pw (fun h => hab (by cases h; rfl))))

private lemma SixLevelTowerDecomp.stage6_disj_body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) (j : dec.Stage5Idx) :
    Disjoint (dec.stage6 j).interiorSupport dec.body5Support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible :=
    dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  have hsub5 : (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _
  have hsub4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    (dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ (ha₅ i₁ i₂ i₃ i₄).inside i₅)
  have hsub3 : (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    (dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (ha₄ i₁ i₂ i₃).inside i₄)
  have hsub2 : (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    (dec.h₃ i₁ i₂ i₃).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (ha₃ i₁ i₂).inside i₃)
  have hsub1 : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
    (dec.h₂ i₁ i₂).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ (ha₂ i₁).inside i₂)
  have h1 := (((hsub5.trans hsub4).trans hsub3).trans hsub2).trans hsub1
  have h2 := ((hsub5.trans hsub4).trans hsub3).trans hsub2
  have h3 := (hsub5.trans hsub4).trans hsub3
  have h4 := hsub5.trans hsub4
  unfold SixLevelTowerDecomp.body5Support
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    ((ha₁.interior_disjoint i₁).mono_left h1)
    (disjoint_iUnion_right.mpr fun k₁ => ?_))
    (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ => ?_))
    (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun k₃ => ?_))
    (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ =>
      disjoint_iUnion_right.mpr fun k₃ => disjoint_iUnion_right.mpr fun k₄ => ?_)
  · by_cases h : k₁ = i₁
    · subst k₁; exact ((ha₂ i₁).interior_disjoint i₂).mono_left h2
    · exact (ha₁.sibling_interior_disjoint (Ne.symm h)).mono h1 (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.stage _)
  · by_cases he1 : k₁ = i₁
    · subst k₁; by_cases he2 : k₂ = i₂
      · subst k₂; exact ((ha₃ i₁ i₂).interior_disjoint i₃).mono_left h3
      · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm he2)).mono h2 (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.stage _)
    · exact (ha₁.sibling_interior_disjoint (Ne.symm he1)).mono h1
        ((congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
  · by_cases he1 : k₁ = i₁
    · subst k₁; by_cases he2 : k₂ = i₂
      · subst k₂; by_cases he3 : k₃ = i₃
        · subst k₃; exact ((ha₄ i₁ i₂ i₃).interior_disjoint i₄).mono_left h4
        · exact ((ha₃ i₁ i₂).sibling_interior_disjoint (Ne.symm he3)).mono h3 (congrArg Tower.support (dec.eq₄ i₁ i₂ k₃) ▸ Tower.stage _)
      · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm he2)).mono h2
          ((congrArg Tower.support (dec.eq₄ i₁ k₂ k₃) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.child_subset _ k₃))
    · exact (ha₁.sibling_interior_disjoint (Ne.symm he1)).mono h1
        (((congrArg Tower.support (dec.eq₄ k₁ k₂ k₃) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.child_subset _ k₃)).trans
          (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
  · by_cases he1 : k₁ = i₁
    · subst k₁; by_cases he2 : k₂ = i₂
      · subst k₂; by_cases he3 : k₃ = i₃
        · subst k₃; by_cases he4 : k₄ = i₄
          · subst k₄; exact ((ha₅ i₁ i₂ i₃ i₄).interior_disjoint i₅).mono_left hsub5
          · exact ((ha₄ i₁ i₂ i₃).sibling_interior_disjoint (Ne.symm he4)).mono h4 (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ k₄) ▸ Tower.stage _)
        · exact ((ha₃ i₁ i₂).sibling_interior_disjoint (Ne.symm he3)).mono h3
            ((congrArg Tower.support (dec.eq₅ i₁ i₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ i₁ i₂ k₃) ▸ Tower.child_subset _ k₄))
      · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm he2)).mono h2
          (((congrArg Tower.support (dec.eq₅ i₁ k₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ i₁ k₂ k₃) ▸ Tower.child_subset _ k₄)).trans
            (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.child_subset _ k₃))
    · exact (ha₁.sibling_interior_disjoint (Ne.symm he1)).mono h1
        ((((congrArg Tower.support (dec.eq₅ k₁ k₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ k₁ k₂ k₃) ▸ Tower.child_subset _ k₄)).trans
          (congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.child_subset _ k₃)).trans (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))

private lemma SixLevelTowerDecomp.stage6_pw {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) :
    Pairwise (fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (dec.stage6 j₁).interiorSupport (dec.stage6 j₂).interiorSupport) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible :=
    dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  rintro ⟨a₁, a₂, a₃, a₄, a₅⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩ hne
  have hsub (i₁ i₂ i₃ i₄ i₅) :
      (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _
  have hup4 (i₁ i₂ i₃ i₄ i₅) :
      (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    (dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ (ha₅ i₁ i₂ i₃ i₄).inside i₅)
  have hup3 (i₁ i₂ i₃ i₄) :
      (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    (dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (ha₄ i₁ i₂ i₃).inside i₄)
  have hup2 (i₁ i₂ i₃) :
      (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    (dec.h₃ i₁ i₂ i₃).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (ha₃ i₁ i₂).inside i₃)
  have hup1 (i₁ i₂) :
      (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
    (dec.h₂ i₁ i₂).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ (ha₂ i₁).inside i₂)
  by_cases h1 : a₁ = b₁
  · subst b₁; by_cases h2 : a₂ = b₂
    · subst b₂; by_cases h3 : a₃ = b₃
      · subst b₃; by_cases h4 : a₄ = b₄
        · subst b₄
          exact ((ha₅ a₁ a₂ a₃ a₄).apart (fun h => hne (by subst h; rfl))).mono (hsub _ _ _ _ _) (hsub _ _ _ _ _)
        · exact ((ha₄ a₁ a₂ a₃).apart h4).mono ((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)) ((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _))
      · exact ((ha₃ a₁ a₂).apart h3).mono (((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _))
          (((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _))
    · exact ((ha₂ a₁).apart h2).mono
        ((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _))
        ((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _))
  · exact (ha₁.apart h1).mono
      (((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _)).trans (hup1 _ _))
      (((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _)).trans (hup1 _ _))

end SixLevelDecomp

/-! ## Section 2 — `(-)`-Side Stage-6 Replacement Preserving `P1BDirectRerootedSixLevel` -/

section Stage6Replacement

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Stage-6 `(-)`-Side Surgical Replacement (`p1bStep3_replace_minus_stage6`)**:
Replaces ONLY the `(-)`-side Stage-6 `.partiallyCapped` stages of `T6 : P1BDirectRerootedSixLevel`
by new `.partiallyCapped` stages `r₆_new` inside pairwise-disjoint open boxes `U_box ⊆ T6.W`
(disjoint from `body5Support`, `(+)`-side Stage `6`, `T6.L`, `(+)`-side `U_mod`, and the collar
half), returning an updated **`T6' : P1BDirectRerootedSixLevel D H5.U k`** with identical
`W, Φ, L, innerBoundary, collar, R, t₀`, preserved `image_sub : Φ '' W ⊆ H5.U k`, and preserved
`(+)`-side stages and terminals! -/
theorem p1bStep3_replace_minus_stage6
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (r₆_new : ∀ _j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, TowerStage .partiallyCapped)
    (D_new : ∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, (r₆_new j).Outlet → ambientSelfMap)
    (U_new : ∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, (r₆_new j).Outlet → Set complexTwoSpace)
    (U_box : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (hGerm_new : ∀ j, SameBoundaryGerm (r₆_new j).surface.attachingBoundary.chart
      (dec.stage5OutletCircle j.1).chart)
    (hBox_sub_W : ∀ j, U_box j ⊆ T6.W)
    (hBox_disj_body : ∀ j, Disjoint (U_box j) (dec.body5Support ∪ T6.L))
    (hBox_disj_plus : ∀ j (j' : dec.Stage5Idx), dec.isPlus5 j' = true →
      Disjoint (U_box j) (dec.stage6 j').support)
    (hBox_disj_plus_Umod : ∀ j (t : T6.tower.Terminal), dec.isPlusTerminal t = true →
      Disjoint (U_box j) (T6.U_mod t))
    (hBox_disj_collar : ∀ j, Disjoint (T6.Φ '' U_box j) (T6.collar.collarMap '' outerCollarClosedHalf))
    (hBox_pw : Pairwise (fun j₁ j₂ => Disjoint (U_box j₁) (U_box j₂)))
    (hNew_int_box : ∀ j, (r₆_new j).interiorSupport ⊆ U_box j)
    (hDnew_diffeo : ∀ j o, DiffeoOn (D_new j o) (zeroSlice closedUnitDisk))
    (hDnew_germ : ∀ j o, SameBoundaryGerm (D_new j o) ((r₆_new j).outletCircle o).chart)
    (hUnew_open : ∀ j o, IsOpen (U_new j o))
    (hUnew_disk : ∀ j o, D_new j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_new j o)
    (hUnew_sub_box : ∀ j o, U_new j o ⊆ U_box j)
    (hUnew_avoid : ∀ j o, Disjoint (U_new j o) (r₆_new j).support)
    (hUnew_pair : ∀ j, Pairwise (fun o₁ o₂ => Disjoint (U_new j o₁) (U_new j o₂))) :
    ∃ T6' : P1BDirectRerootedSixLevel D H5.U k,
      T6'.W = T6.W ∧ T6'.Φ = T6.Φ ∧ T6'.L = T6.L ∧
      range T6'.collar.collarMap = range T6.collar.collarMap ∧
      T6'.tower = dec.rebuildTower (dec.replaceMinusStage6 r₆_new) := by
  classical
  set r₆' := dec.replaceMinusStage6 r₆_new
  have hr₆'_neg {j : dec.Stage5Idx} (h : dec.isPlus5 j = false) : r₆' j = r₆_new ⟨j, h⟩ :=
    dec.replaceMinusStage6_neg r₆_new h
  have hr₆'_pos {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) : r₆' j = dec.stage6 j :=
    dec.replaceMinusStage6_pos r₆_new h
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible :=
    dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  have hplus_germ (j : dec.Stage5Idx) :
      SameBoundaryGerm (dec.stage6 j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart := by
    rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
    have h := (ha₅ i₁ i₂ i₃ i₄).entry i₅
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅] at h; exact h
  have htip5 (j : dec.Stage5Idx) : (dec.stage5OutletCircle j).support ⊆ dec.body5Support :=
    ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).tips j.2.2.2.2).trans
      ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).nostrict.trans
        (fun _ hx => Or.inr (mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨j.2.1,
          mem_iUnion.mpr ⟨j.2.2.1, mem_iUnion.mpr ⟨j.2.2.2.1, hx⟩⟩⟩⟩)))
  have hr₆'_germ (j : dec.Stage5Idx) :
      SameBoundaryGerm (r₆' j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart := by
    by_cases h : dec.isPlus5 j = false
    · rw [hr₆'_neg h]; exact hGerm_new ⟨j, h⟩
    · rw [hr₆'_pos h]; exact hplus_germ j
  have hr₆'_disj_body (j : dec.Stage5Idx) : Disjoint (r₆' j).interiorSupport dec.body5Support := by
    by_cases h : dec.isPlus5 j = false
    · rw [hr₆'_neg h]; exact (hBox_disj_body ⟨j, h⟩).mono (hNew_int_box ⟨j, h⟩) subset_union_left
    · rw [hr₆'_pos h]; exact dec.stage6_disj_body5 T6.admissible j
  have hr₆'_pw : Pairwise (fun j₁ j₂ => Disjoint (r₆' j₁).interiorSupport (r₆' j₂).interiorSupport) := by
    intro j₁ j₂ hne
    by_cases h1 : dec.isPlus5 j₁ = false <;> by_cases h2 : dec.isPlus5 j₂ = false
    · rw [hr₆'_neg h1, hr₆'_neg h2]
      exact (hBox_pw (fun heq => hne (congrArg Subtype.val heq))).mono
        (hNew_int_box ⟨j₁, h1⟩) (hNew_int_box ⟨j₂, h2⟩)
    · rw [hr₆'_neg h1, hr₆'_pos h2]
      exact (hBox_disj_plus ⟨j₁, h1⟩ j₂ (Bool.eq_true_of_not_eq_false h2)).mono
        (hNew_int_box ⟨j₁, h1⟩) (dec.stage6 j₂).nostrict
    · rw [hr₆'_pos h1, hr₆'_neg h2]
      exact ((hBox_disj_plus ⟨j₂, h2⟩ j₁ (Bool.eq_true_of_not_eq_false h1)).mono
        (hNew_int_box ⟨j₂, h2⟩) (dec.stage6 j₁).nostrict).symm
    · rw [hr₆'_pos h1, hr₆'_pos h2]
      exact dec.stage6_pw T6.admissible hne
  set T' := dec.rebuildTower r₆'
  have hT'_adm : T'.Admissible := dec.rebuildTower_admissible T6.admissible r₆' hr₆'_germ hr₆'_disj_body hr₆'_pw
  have hr₆'_supp_sub (j : dec.Stage5Idx) : (r₆' j).support ⊆ T6.tower.support ∪
      ⋃ j' : {j : dec.Stage5Idx // dec.isPlus5 j = false}, U_box j' := by
    by_cases h : dec.isPlus5 j = false
    · rw [hr₆'_neg h, (r₆_new ⟨j, h⟩).support_eq_union, (hGerm_new ⟨j, h⟩).framedCircle_image_eq]
      exact union_subset
        ((hNew_int_box ⟨j, h⟩).trans ((subset_iUnion U_box ⟨j, h⟩).trans subset_union_right))
        (((htip5 j).trans dec.body5Support_subset).trans subset_union_left)
    · rw [hr₆'_pos h]; exact (dec.stage6_subset j).trans subset_union_left
  have hT'_supp_sub : T'.support ⊆ T6.tower.support ∪
      ⋃ j' : {j : dec.Stage5Idx // dec.isPlus5 j = false}, U_box j' := by
    rw [dec.rebuildTower_support]
    exact union_subset (dec.body5Support_subset.trans subset_union_left) (iUnion_subset hr₆'_supp_sub)
  have hBase'_sub : T'.support ∪ T6.L ⊆ T6.W :=
    union_subset (hT'_supp_sub.trans (union_subset (subset_union_left.trans T6.base_sub) (iUnion_subset hBox_sub_W)))
      (subset_union_right.trans T6.base_sub)
  have hBase'_clear : Disjoint (T6.Φ '' T'.interiorSupport) (T6.collar.collarMap '' outerCollarClosedHalf) := by
    have hint_sub : T'.interiorSupport ⊆ T6.tower.interiorSupport ∪
        ⋃ j' : {j : dec.Stage5Idx // dec.isPlus5 j = false}, U_box j' := by
      intro x hx
      rcases hT'_supp_sub hx.1 with hT | hU
      · exact Or.inl ⟨hT, by rw [← dec.rebuildTower_attachingBoundary r₆']; exact hx.2⟩
      · exact Or.inr hU
    refine (Disjoint.union_left T6.base_clear (disjoint_iUnion_left.mpr hBox_disj_collar)).mono_left ?_
    rw [← image_iUnion, ← image_union]; exact image_mono hint_sub
  let oldTermOf {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) : T6.tower.Terminal :=
    dec.terminalToSigma.symm ⟨j, outletCastEquiv (hr₆'_pos h) o⟩
  have holdTerm_plus {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) :
      dec.isPlusTerminal (oldTermOf h o) = true := by
    dsimp only [SixLevelTowerDecomp.isPlusTerminal, oldTermOf]
    rw [Equiv.apply_symm_apply]; exact Bool.eq_true_of_not_eq_false h
  have holdTerm_germ {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) :
      SameBoundaryGerm (T6.tower.terminalBoundary (oldTermOf h o)).chart ((r₆' j).outletCircle o).chart := by
    rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
    have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
      dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₁ i₂ i₃ i₄).sub i₅
    set o' := outletCastEquiv (hr₆'_pos h) o
    rw [← outletCircle_outletCastEquiv (hr₆'_pos h) o,
      show T6.tower.terminalBoundary (oldTermOf h o) = (dec.h₆ i₁ i₂ i₃ i₄ i₅ o').attachingBoundary from
        dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o']
    exact ha₆.entry o'
  let sigOf := dec.rebuildTermEquiv r₆'
  let D_o' : T'.Terminal → ambientSelfMap := fun t' =>
    let s := sigOf t'
    if h : dec.isPlus5 s.1 = false then D_new ⟨s.1, h⟩ (outletCastEquiv (hr₆'_neg h) s.2)
    else T6.D_o (oldTermOf h s.2)
  let U_mod' : T'.Terminal → Set complexTwoSpace := fun t' =>
    let s := sigOf t'
    if h : dec.isPlus5 s.1 = false then U_new ⟨s.1, h⟩ (outletCastEquiv (hr₆'_neg h) s.2)
    else T6.U_mod (oldTermOf h s.2)
  have hD'_diffeo (t' : T'.Terminal) : DiffeoOn (D_o' t') (zeroSlice closedUnitDisk) := by
    dsimp only [D_o']; split_ifs with h
    · exact hDnew_diffeo _ _
    · exact T6.D_diffeo _
  have hD'_germ (t' : T'.Terminal) : SameBoundaryGerm (D_o' t') (T'.terminalBoundary t').chart := by
    rw [dec.rebuildTerm_boundary r₆' t']; dsimp only [D_o', sigOf]; split_ifs with h
    · rw [← outletCircle_outletCastEquiv (hr₆'_neg h)]; exact hDnew_germ _ _
    · exact (T6.D_germ _).trans (holdTerm_germ h _)
  have hU'_open (t' : T'.Terminal) : IsOpen (U_mod' t') := by
    dsimp only [U_mod']; split_ifs with h
    · exact hUnew_open _ _
    · exact T6.model_open _
  have hU'_disk (t' : T'.Terminal) : D_o' t' '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod' t' := by
    dsimp only [D_o', U_mod']; split_ifs with h
    · exact hUnew_disk _ _
    · exact T6.model_disk _
  have hU'_avoid (t' : T'.Terminal) : Disjoint (U_mod' t') (T'.support ∪ T6.L) := by
    dsimp only [U_mod']; split_ifs with h
    · set j₀ : {j : dec.Stage5Idx // dec.isPlus5 j = false} := ⟨(sigOf t').1, h⟩
      set o₀ := outletCastEquiv (hr₆'_neg h) (sigOf t').2
      rw [dec.rebuildTower_support, union_right_comm]
      refine Disjoint.union_right ((hBox_disj_body j₀).mono_left (hUnew_sub_box j₀ o₀))
        (disjoint_iUnion_right.mpr fun j => ?_)
      by_cases hj : j = j₀.1
      · subst hj; rw [hr₆'_neg j₀.2]; exact hUnew_avoid j₀ o₀
      · by_cases h' : dec.isPlus5 j = false
        · rw [hr₆'_neg h', (r₆_new ⟨j, h'⟩).support_eq_union, (hGerm_new ⟨j, h'⟩).framedCircle_image_eq]
          exact Disjoint.union_right
            ((hBox_pw (fun heq => hj (congrArg Subtype.val heq).symm)).mono
              (hUnew_sub_box j₀ o₀) (hNew_int_box ⟨j, h'⟩))
            ((hBox_disj_body j₀).mono (hUnew_sub_box j₀ o₀) ((htip5 j).trans subset_union_left))
        · rw [hr₆'_pos h']
          exact (hBox_disj_plus j₀ j (Bool.eq_true_of_not_eq_false h')).mono_left (hUnew_sub_box j₀ o₀)
    · have hSub : T'.support ∪ T6.L ⊆ (T6.tower.support ∪ T6.L) ∪
          ⋃ j' : {j : dec.Stage5Idx // dec.isPlus5 j = false}, U_box j' :=
        union_subset (hT'_supp_sub.trans (union_subset_union_left _ subset_union_left))
          (subset_union_right.trans subset_union_left)
      exact (Disjoint.union_right (T6.model_avoid _)
        (disjoint_iUnion_right.mpr fun j' => (hBox_disj_plus_Umod j' _ (holdTerm_plus h _)).symm)).mono_right hSub
  have hU'_pair : Pairwise (fun t₁ t₂ => Disjoint (U_mod' t₁) (U_mod' t₂)) := by
    intro t₁ t₂ hne
    have hsig_ne : sigOf t₁ ≠ sigOf t₂ := sigOf.injective.ne hne
    dsimp only [U_mod']
    generalize sigOf t₁ = s₁ at hsig_ne ⊢
    generalize sigOf t₂ = s₂ at hsig_ne ⊢
    rcases s₁ with ⟨j₁, o₁⟩; rcases s₂ with ⟨j₂, o₂⟩
    by_cases h1 : dec.isPlus5 j₁ = false <;> by_cases h2 : dec.isPlus5 j₂ = false
    · simp only [dite_eq_left h1, dite_eq_left h2]
      by_cases hj : j₁ = j₂
      · subst hj
        exact hUnew_pair ⟨j₁, h1⟩ (fun heq => hsig_ne (Sigma.ext rfl
          (heq_of_eq ((outletCastEquiv (hr₆'_neg h1)).injective heq))))
      · exact (hBox_pw (fun heq => hj (congrArg Subtype.val heq))).mono
          (hUnew_sub_box _ _) (hUnew_sub_box _ _)
    · simp only [dite_eq_left h1, dite_eq_right h2]
      exact (hBox_disj_plus_Umod ⟨j₁, h1⟩ _ (holdTerm_plus h2 _)).mono_left (hUnew_sub_box _ _)
    · simp only [dite_eq_right h1, dite_eq_left h2]
      exact ((hBox_disj_plus_Umod ⟨j₂, h2⟩ _ (holdTerm_plus h1 _)).mono_left (hUnew_sub_box _ _)).symm
    · simp only [dite_eq_right h1, dite_eq_right h2]
      apply T6.model_pair
      intro heq
      have hinv := dec.terminalToSigma.symm.injective heq
      have hj : j₁ = j₂ := congrArg Sigma.fst hinv
      subst hj
      have ho := eq_of_heq (Sigma.mk.inj hinv).2
      exact hsig_ne (Sigma.ext rfl (heq_of_eq ((outletCastEquiv (hr₆'_pos h1)).injective ho)))
  exact ⟨{
    tower := T', admissible := hT'_adm,
    levels := dec.rebuildTower_hasLevels r₆',
    uncapped_nonempty := dec.rebuildTower_uncappedNonempty r₆',
    W := T6.W, Φ := T6.Φ, chart := T6.chart, openW := T6.openW, openV := T6.openV,
    chart_eq := T6.chart_eq, smooth := T6.smooth, regular := T6.regular, injective := T6.injective,
    L := T6.L, compactL := T6.compactL, base_sub := hBase'_sub, image_sub := T6.image_sub,
    innerBoundary := T6.innerBoundary, collar := T6.collar, collar_sub_stage1 := T6.collar_sub_stage1,
    R := T6.R, R_pos := T6.R_pos, t₀ := T6.t₀, t₀_lt := T6.t₀_lt,
    product_eq := fun p hlo hhi => by
      rw [dec.rebuildTower_attachingBoundary r₆']; exact T6.product_eq p hlo hhi,
    old_inner_far := T6.old_inner_far, base_clear := hBase'_clear,
    D_o := D_o', U_mod := U_mod', D_diffeo := hD'_diffeo, D_germ := hD'_germ,
    model_open := hU'_open, model_disk := hU'_disk, model_avoid := hU'_avoid, model_pair := hU'_pair },
    rfl, rfl, rfl, rfl, rfl⟩

end Stage6Replacement

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_unpack_sixLevel
#print axioms Poincare4DModern.Core.SixLevelTowerDecomp.rebuildTower_admissible
#print axioms Poincare4DModern.Core.p1bStep3_replace_minus_stage6
