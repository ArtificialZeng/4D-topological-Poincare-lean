-- DS-151: actual original-data uniform proper collapse.
--
-- The canonical finite family below is Codex's corrected, compiled same-D /
-- same-G producer `Poincare4D.OriginalFiniteProperCollapse.stageFamily`.
-- This file does not reimplement that family and does not select any new
-- half-handle witness.  It consumes the already compiled actual proper
-- terminal for that family and exposes the result on the literal original
-- stage carrier `D.Aplus`.
import OriginalStageFamilyBinding
import ActualProperHalfhandleHomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.OriginalActualProperCollapse

open Poincare4D.OriginalFinitePi0Augmentation
open Poincare4D.OriginalFiniteProperCollapse
open Poincare4D.ActualHalfhandleAdjunction
open Poincare4D.ActualCompactProperHalfhandleHomotopy
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualFiniteSmoothRetainedHalfhandles ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualHalfhandleAdjunction

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {low mid deep : ℕ} {hmd : mid ≤ deep}

/-! ## Checkpoint 1: canonical actual collapse on the SAME original `D` -/

/-- The canonical actual collapse on the literal original finite stage carrier.
It is DS146's actual collapse applied to the corrected compiled same-D/same-G
`stageFamily`; both the family and the carrier are the original `D` data. -/
def collapse (D : FiniteStageGeometry R low mid deep hmd) :
    C(I × D.Aplus, D.Aplus) :=
  Poincare4D.ActualHalfhandleAdjunction.actualCollapse (stageFamily D)

/-- Canonical-collapse identity: the carrier and the family are definitionally
the same ones supplied by Codex's compiled `stageFamily D`. -/
theorem collapse_eq_actualCollapse (D : FiniteStageGeometry R low mid deep hmd) :
    collapse D =
      Poincare4D.ActualHalfhandleAdjunction.actualCollapse (stageFamily D) := rfl

/-- Pointwise form of the canonical-collapse identity, with the SAME original
carrier `D.Aplus` on both sides. -/
@[simp] theorem collapse_apply (D : FiniteStageGeometry R low mid deep hmd)
    (u : I) (y : D.Aplus) :
    collapse D (u,y) =
      Poincare4D.ActualHalfhandleAdjunction.actualCollapse (stageFamily D) (u,y) := rfl

/-- The literal actual relative core of the original carrier: the original
retained middle tail together with the literal physical bottom and top traces
inside the SAME `D.Aplus`.  This is not the whole ambient `W`. -/
def core (D : FiniteStageGeometry R low mid deep hmd) : Set D.Aplus :=
  {y | y.val ∈ retainedSet R mid ∨
    y.val ∈ range (bottom (U:Set P)) ∨
    y.val ∈ range (top (U:Set P))}

/-- The literal core is exactly DS146's `RelativeCore` for the canonical
same-D/same-G family; `Aold R mid` is `retainedSet R mid` by definition. -/
theorem core_eq_relativeCore (D : FiniteStageGeometry R low mid deep hmd) :
    core D = RelativeCore (stageFamily D) := rfl

/-- Membership in the canonical literal core, unfolded. -/
theorem mem_core_iff (D : FiniteStageGeometry R low mid deep hmd) (y : D.Aplus) :
    y ∈ core D ↔
      y.val ∈ retainedSet R mid ∨
        y.val ∈ range (bottom (U:Set P)) ∨
        y.val ∈ range (top (U:Set P)) :=
  Iff.rfl

/-- The explicit output contract of the actual finite proper relative collapse
on the SAME original `D`.  Every clause is about the already defined canonical
`collapse D`; no arbitrary map, family or certificate is an input. -/
def ActualFiniteProperCollapse
    (D : FiniteStageGeometry R low mid deep hmd) : Prop :=
  ∃ K : Set D.Aplus, IsCompact K ∧
    (∀ (u : I) (y : D.Aplus), y ∉ K → collapse D (u,y) = y) ∧
    (∀ u : I, MapsTo (fun y : D.Aplus => collapse D (u,y)) K K) ∧
    IsProperMap (collapse D) ∧
    (∀ C : Set D.Aplus, IsCompact C → IsCompact ((collapse D) ⁻¹' C)) ∧
    (∀ u : I, IsProperMap (fun y : D.Aplus => collapse D (u,y))) ∧
    (∀ (u : I) (y : D.Aplus), y ∈ core D → collapse D (u,y) = y) ∧
    (∀ y : D.Aplus, collapse D (0,y) = y) ∧
    (∀ y : D.Aplus, collapse D (1,y) ∈ core D)

/-- **Checkpoint 1.**  The actual compact/proper relative collapse terminal,
specialized to the canonical same-D/same-G family.  The actual compact support,
properness and all relative laws are produced internally by the compiled
`exists_actual_compact_proper_relative_collapse`; nothing is assumed. -/
theorem actual_finite_proper_collapse
    (D : FiniteStageGeometry R low mid deep hmd) :
    ActualFiniteProperCollapse D :=
  exists_actual_compact_proper_relative_collapse (stageFamily D)

/-! ## Checkpoint 2: eliminate every selected geometry input -/

/-- Actual original-data uniform finite proper collapse.  The SAME original
protected family `j,k`, the SAME original `hjk` and the SAME original finite
geometric witnesses `D` supplied by `exists_original_finite_pi0_augmentation`
are retained; the only added conclusion is the canonical actual proper
collapse on the SAME `D`.  No new half-handle selection is made. -/
theorem exists_original_finite_proper_collapse (R : OriginalRealization U) :
    ∃ j k : ℕ → ℕ, j 0 = 0 ∧ StrictMono j ∧ (∀ m : ℕ, ∃ n : ℕ, m < j n) ∧
      ∃ hjk : ∀ n : ℕ, j n < k n ∧ k n < j (n+1),
      ∀ n : ℕ, ∃ D : FiniteStageGeometry R (j n) (k n) (j (n+1)) (hjk n).2.le,
        FiniteStageControl R D ∧ ActualFiniteProperCollapse D := by
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hsupply⟩ :=
    exists_original_finite_pi0_augmentation R
  exact ⟨j,k,hj0,hjmono,hjcofinal,hjk,fun n => by
    obtain ⟨D,hD⟩ := hsupply n
    exact ⟨D,hD,actual_finite_proper_collapse D⟩⟩

end Poincare4D.OriginalActualProperCollapse
