import AmbientSmoothLevelFactor

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Topology.Morse

section GenericVariants
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  (A Bd : M → Prop) (D : ∀ x : {x : M // A x}, AmbientSmoothLevelChart I A Bd x)
  {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X]
  {n : WithTop ℕ∞} (hn : n≤∞)
  {f : X → {x : M // A x}} {s : Set X} {z : X}
include hn

theorem ambientSmoothLevel_contMDiffAt_iff :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiffAt J (𝓡∂ 4) n f z ↔ ContMDiffAt J I n (Subtype.val ∘ f) z :=
  ambientSmoothLevel_contMDiffWithinAt_iff I A Bd D hn

theorem ambientSmoothLevel_contMDiffOn_iff :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiffOn J (𝓡∂ 4) n f s ↔ ContMDiffOn J I n (Subtype.val ∘ f) s := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  constructor
  · intro hf z hz
    exact (ambientSmoothLevel_contMDiffWithinAt_iff I A Bd D hn).mp (hf z hz)
  · intro hf z hz
    exact (ambientSmoothLevel_contMDiffWithinAt_iff I A Bd D hn).mpr (hf z hz)

theorem ambientSmoothLevel_contMDiff_iff :
    let _ := ambientSmoothLevelChartedSpace I A Bd D
    ContMDiff J (𝓡∂ 4) n f ↔ ContMDiff J I n (Subtype.val ∘ f) := by
  let _ := ambientSmoothLevelChartedSpace I A Bd D
  constructor
  · intro hf z
    exact (ambientSmoothLevel_contMDiffAt_iff I A Bd D hn).mp (hf z)
  · intro hf z
    exact (ambientSmoothLevel_contMDiffAt_iff I A Bd D hn).mpr (hf z)
end GenericVariants

section Actual
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)
  {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X]
  {n : WithTop ℕ∞} (hn : n≤∞)
  {f : X → FullLevel U g c} {s : Set X} {z : X}
include hn

/-- Exact reverse factor criterion for the ACTUAL original full level.
Every smooth chart certificate is produced internally from original g. -/
theorem actualFullLevel_contMDiffWithinAt_iff :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    ContMDiffWithinAt J (𝓡∂ 4) n f s z ↔
      ContMDiffWithinAt J nativeModel n (Subtype.val ∘ f) s z :=
  ambientSmoothLevel_contMDiffWithinAt_iff nativeModel (fun x=>g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT) hn

theorem actualFullLevel_contMDiffAt_iff :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    ContMDiffAt J (𝓡∂ 4) n f z ↔
      ContMDiffAt J nativeModel n (Subtype.val ∘ f) z :=
  actualFullLevel_contMDiffWithinAt_iff U g hg c hrI hrB hrT hn

theorem actualFullLevel_contMDiffOn_iff :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    ContMDiffOn J (𝓡∂ 4) n f s ↔
      ContMDiffOn J nativeModel n (Subtype.val ∘ f) s :=
  ambientSmoothLevel_contMDiffOn_iff nativeModel (fun x=>g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT) hn

theorem actualFullLevel_contMDiff_iff :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    ContMDiff J (𝓡∂ 4) n f ↔ ContMDiff J nativeModel n (Subtype.val ∘ f) :=
  ambientSmoothLevel_contMDiff_iff nativeModel (fun x=>g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT) hn

/-- A true original ambient smooth map valued on g=c has a genuinely
smooth factor through this literal original level. No smooth factor is
supplied as a premise. -/
theorem actualFullLevel_contMDiff_factor
    (a : X → CappedCylinder (U : Set P)) (ha : ContMDiff J nativeModel n a)
    (hlevel : ∀ x, g (a x)=c) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    ContMDiff J (𝓡∂ 4) n (fun x=> (⟨a x,hlevel x⟩ : FullLevel U g c)) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  exact (actualFullLevel_contMDiff_iff U g hg c hrI hrB hrT hn).mpr ha
end Actual
end Poincare4D.ActualRegularMiddleLevelSmooth
