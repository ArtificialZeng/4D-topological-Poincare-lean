import I3USideContourLowerBound

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A based loop detected by a map constant on one physical side. -/
structure SideLoopDetector (X : Set (W U)) (s : Side) (T : Type) [TopologicalSpace T] where
  value : T
  map : C(X,T)
  side_const : ∀ x : X, x.val ∈ sideSet U s → map x = value
  base : SidePart s X
  loop : Path (intoTail s X base) (intoTail s X base)
  essential : ¬ (loop.map map.continuous).Homotopic (Path.refl (map (intoTail s X base)))

theorem SideLoopDetector.obstructs {X : Set (W U)} {s : Side} {T : Type} [TopologicalSpace T]
    (D : SideLoopDetector X s T) : ¬ SideHasRepresentatives X s := by
  intro h
  obtain ⟨δ,⟨H⟩⟩ := h D.base D.base D.loop
  have he : ((δ.map (intoTail s X).continuous).map D.map.continuous) =
      Path.refl (D.map (intoTail s X D.base)) := by
    apply Path.ext
    funext t
    exact (D.side_const _ (δ t).property.2).trans (D.side_const _ D.base.property.2).symm
  exact D.essential ⟨(H.map D.map).cast rfl he⟩

/-- A stratum-preserving retraction transports any side obstruction up to
the larger tail without changing what the detector reads on its loop. -/
def SideLoopDetector.alongRetraction {A Y : Set (W U)} {s : Side} {T : Type} [TopologicalSpace T]
    (D : SideLoopDetector A s T) (hAY : A ⊆ Y) (F : C(Y,A))
    (hFix : ∀ x : A, F (inc A Y hAY x) = x)
    (hSide : ∀ x : Y, x.val ∈ sideSet U s → (F x).val ∈ sideSet U s) :
    SideLoopDetector Y s T where
  value := D.value
  map := D.map.comp F
  side_const := fun x hx => D.side_const _ (hSide x hx)
  base := intoSide s hAY D.base
  loop := D.loop.map (inc A Y hAY).continuous
  essential := by
    intro H
    apply D.essential
    have hp : (D.map.comp F) (intoTail s Y (intoSide s hAY D.base)) =
        D.map (intoTail s A D.base) := by
      change D.map (F (inc A Y hAY (intoTail s A D.base))) = _
      exact congrArg D.map (hFix (intoTail s A D.base))
    obtain ⟨H⟩ := H
    let H' := H.pathCast hp.symm hp.symm
    have hl : ((D.loop.map (inc A Y hAY).continuous).map (D.map.comp F).continuous).cast
        hp.symm hp.symm = D.loop.map D.map.continuous := by
      apply Path.ext
      funext t
      exact congrArg D.map (hFix (D.loop t))
    have hr : (Path.refl ((D.map.comp F) (intoTail s Y (intoSide s hAY D.base)))).cast
        hp.symm hp.symm = Path.refl (D.map (intoTail s A D.base)) := by
      apply Path.ext
      funext t
      exact hp
    exact ⟨H'.cast hl hr⟩

end Poincare4D.H1.Handle.I3U
