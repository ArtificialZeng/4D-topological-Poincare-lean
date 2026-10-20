-- DS-154: thinned physical kernels on actual adjacent cofinal levels.
--
-- The strictly increasing selector `f` produced by the compact-exhaustion
-- reindexing (DS153) skips original levels, while the existing physical
-- one-step kernels of `CofinalPhysicalHalfhandles` only annihilate the
-- immediate predecessor `n+1 -> n`.  This module proves the SAME physical
-- component-kernel control for the actual thinned adjacent levels
-- `f(n+1) -> f n`, retaining the SAME `F`, `f`, physical tails, traces and
-- maps.  No new geometric supplier, independent exhaustion, local path
-- connectedness hypothesis, levelwise pi0 injectivity or rounding is added.
import CofinalPhysicalHalfhandles
import ActualPhysicalCompactCuts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ThinnedPhysicalKernels

open Poincare4D.ActualCofinalPhysicalHalfhandles
open Poincare4D.ActualCofinalFiniteAugmentation
open Poincare4D.CofinalCompactCuts
open Poincare4D.ActualPhysicalCompactCuts
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualPhysicalStageRefinement ActualPhysicalForestConnectivity

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {X : Type} [TopologicalSpace X]

/-! ## CP1: exact thinned carriers and the kernel predicate -/

/-- The actual monotone inclusion of a deeper physical tail into a shallower
one, with the physical point itself literally preserved.  It is the same
`physicalTail` family of the same `F`; no reindexed or replacement tail is
introduced. -/
def physicalTailInclusion (F : CofinalFamily R) {m n : ℕ} (hmn : m ≤ n) :
    C(physicalTail F n, physicalTail F m) where
  toFun x := ⟨x.val, physicalTail_antitone F hmn x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The genuine adjacent thinned trace inclusion
`endTrace F e (f(n+1)) -> endTrace F e (f n)`, with the physical point
literally preserved.  Nesting is the actual antitonicity of the same physical
tails along the strict monotonicity of `f`. -/
def thinnedEndToPrevious (F : CofinalFamily R) (f : ℕ → ℕ) (hf : StrictMono f)
    (e : C(X, CappedCylinder (U:Set P))) (n : ℕ) :
    C(endTrace F e (f (n+1)), endTrace F e (f n)) where
  toFun x := ⟨x.val, physicalTail_antitone F (hf.monotone (Nat.le_succ n)) x.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The exact physical component-kernel control at the thinned adjacent
levels `f(n+1) -> f n`, with the same carriers and maps as the one-step
physical kernel predicate. -/
def ThinnedKernelControl (F : CofinalFamily R) (f : ℕ → ℕ) (hf : StrictMono f)
    (e : C(X, CappedCylinder (U:Set P))) (n : ℕ) : Prop :=
  ∀ c d : ConnectedComponents (endTrace F e (f (n+1))),
    componentMap (endToTail F e (f (n+1))) c =
      componentMap (endToTail F e (f (n+1))) d →
    componentMap (thinnedEndToPrevious F f hf e n) c =
      componentMap (thinnedEndToPrevious F f hf e n) d

/-! ## CP2: both protected end kernels survive actual adjacent thinning -/

/-- The bottom physical component kernel at actual adjacent thinned levels.
The deeper trace at `f(n+1)` is pushed covariantly into the intermediate
original level `f n + 1` by the actual physical inclusion; the already proved
bottom one-step kernel at the original level `f n` then supplies the path in
`endTrace ... (f n)`, without reflecting any equality into a smaller space. -/
theorem bottom_thinned_kernel (F : CofinalFamily R) (f : ℕ → ℕ)
    (hf : StrictMono f) (n : ℕ) :
    ThinnedKernelControl F f hf (bottom (U:Set P)) n := by
  intro c d hcd
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  let hstep : f n + 1 ≤ f (n+1) := Nat.succ_le_of_lt (hf (Nat.lt_succ_self n))
  let x' : endTrace F (bottom (U:Set P)) (f n + 1) :=
    ⟨x.val, physicalTail_antitone F hstep x.property⟩
  let y' : endTrace F (bottom (U:Set P)) (f n + 1) :=
    ⟨y.val, physicalTail_antitone F hstep y.property⟩
  have hxy' : componentMap (endToTail F (bottom (U:Set P)) (f n + 1))
        (ConnectedComponents.mk x') =
      componentMap (endToTail F (bottom (U:Set P)) (f n + 1))
        (ConnectedComponents.mk y') := by
    exact congrArg (componentMap (physicalTailInclusion F hstep)) hcd
  have hjoin := bottom_next_kernel_joined F (f n) x' y' hxy'
  change ConnectedComponents.mk
      (⟨x.val, physicalTail_antitone F (hf.monotone (Nat.le_succ n)) x.property⟩ :
        endTrace F (bottom (U:Set P)) (f n)) =
    ConnectedComponents.mk
      ⟨y.val, physicalTail_antitone F (hf.monotone (Nat.le_succ n)) y.property⟩
  exact CofinalFamily.component_eq_of_joinedIn _ _ hjoin

/-- The identical actual adjacent thinning of the top physical component
kernel, with the same covariant push and the same original top one-step
kernel on the SAME `F`. -/
theorem top_thinned_kernel (F : CofinalFamily R) (f : ℕ → ℕ)
    (hf : StrictMono f) (n : ℕ) :
    ThinnedKernelControl F f hf (top (U:Set P)) n := by
  intro c d hcd
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  let hstep : f n + 1 ≤ f (n+1) := Nat.succ_le_of_lt (hf (Nat.lt_succ_self n))
  let x' : endTrace F (top (U:Set P)) (f n + 1) :=
    ⟨x.val, physicalTail_antitone F hstep x.property⟩
  let y' : endTrace F (top (U:Set P)) (f n + 1) :=
    ⟨y.val, physicalTail_antitone F hstep y.property⟩
  have hxy' : componentMap (endToTail F (top (U:Set P)) (f n + 1))
        (ConnectedComponents.mk x') =
      componentMap (endToTail F (top (U:Set P)) (f n + 1))
        (ConnectedComponents.mk y') := by
    exact congrArg (componentMap (physicalTailInclusion F hstep)) hcd
  have hjoin := top_next_kernel_joined F (f n) x' y' hxy'
  change ConnectedComponents.mk
      (⟨x.val, physicalTail_antitone F (hf.monotone (Nat.le_succ n)) x.property⟩ :
        endTrace F (top (U:Set P)) (f n)) =
    ConnectedComponents.mk
      ⟨y.val, physicalTail_antitone F (hf.monotone (Nat.le_succ n)) y.property⟩
  exact CofinalFamily.component_eq_of_joinedIn _ _ hjoin

/-! ## CP3: only-R terminal with the SAME `F`, `f`, `E` -/

/-- **CP3.**  From the ONE original realization `R` alone, the module returns
the SAME `F : CofinalFamily R`, the SAME strictly increasing cofinal selector
`f` with `f 0 = 0`, and the SAME actual `CompactExhaustion E` selected by
DS153, whose values are exactly the physical-tail complement closures at the
selected original indices.  It adds the genuine thinned physical component
kernels at every adjacent pair `f(n+1) -> f n` for both protected ends,
together with the original physical compact proper collapse at every selected
level `f n`.  No shell manifold, collar or new exhaustion is invented. -/
theorem exists_original_thinned_physical_compact_control
    (R : OriginalRealization U) :
    ∃ F : CofinalFamily R, ∃ f : ℕ → ℕ, f 0 = 0 ∧ ∃ hf : StrictMono f,
      ∃ E : CompactExhaustion (CappedCylinder (U:Set P)),
        (∀ n, E n = closure ((physicalTail F (f n))ᶜ)) ∧
        (∀ m n, IsCompact (actualShell F (f m) (f n))) ∧
        (∀ n, ThinnedKernelControl F f hf (bottom (U:Set P)) n ∧
               ThinnedKernelControl F f hf (top (U:Set P)) n ∧
               CompactProperCollapseControl F (f n)) := by
  obtain ⟨F, f, hf0, hfmono, E, hE, hShell, _hOld⟩ :=
    exists_original_actual_physical_compact_exhaustion (U := U) R
  exact ⟨F, f, hf0, hfmono, E, hE, hShell,
    fun n => ⟨bottom_thinned_kernel F f hfmono n,
      top_thinned_kernel F f hfmono n,
      physical_compact_proper_collapse F (f n)⟩⟩

end Poincare4D.ThinnedPhysicalKernels
