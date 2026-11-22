import I3UCutObstruction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def pathInside {Z : Type} [TopologicalSpace Z] {A : Set Z} {p q : A}
    (γ : Path p.val q.val) (hγ : ∀ t, γ t ∈ A) : Path p q :=
  ⟨⟨fun t => ⟨γ t,hγ t⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩

/-- A detector defined on a set containing both the old tail and the band
gives a persistent obstruction whenever it separates an off-band loop from
all paths on its physical side. -/
theorem band_side_obstruction_of_loop_image {B X Q : Set (W U)}
    (hXQ : X ⊆ Q) (hBQ : B ⊆ Q) {T : Type} [TopologicalSpace T]
    (F : C(Q,T)) (s : Side) (p : Q) (hp : p.val ∈ sideSet U s) (γ : Path p p)
    (hγ : ∀ t, (γ t).val ∈ X \ B)
    (hConst : ∀ a b : Q, a.val ∈ sideSet U s → b.val ∈ sideSet U s → F a = F b)
    (hNontrivial : ¬ (γ.map F.continuous).Homotopic (Path.refl (F p))) :
    BandSideObstruction B X := by
  classical
  intro Y hY hRep
  have hYQ : Y ⊆ Q := by
    intro x hx
    by_cases hB : x ∈ B
    · exact hBQ hB
    · exact hXQ (hY ▸ (show x ∈ Y \ B from ⟨hx,hB⟩)).1
  have hpXB : p.val ∈ X \ B := γ.source ▸ hγ 0
  let pY : SidePart s Y := ⟨p.val,(hY.symm ▸ hpXB).1,hp⟩
  let η : Path (intoTail s Y pY) (intoTail s Y pY) :=
    pathInside (γ.map continuous_subtype_val) (fun t => (hY.symm ▸ hγ t).1)
  let e : C(Y,T) := F.comp (inc Y Q hYQ)
  obtain ⟨δ,⟨H⟩⟩ := hRep s pY pY η
  have hSide : ((δ.map (intoTail s Y).continuous).map e.continuous) =
      Path.refl (F p) := by
    apply Path.ext
    funext t
    exact hConst _ _ (δ t).property.2 hp
  have hLoop : η.map e.continuous = γ.map F.continuous := Path.ext rfl
  exact hNontrivial ⟨(H.map e).cast hLoop hSide⟩

end Poincare4D.H1.Handle.I3U
