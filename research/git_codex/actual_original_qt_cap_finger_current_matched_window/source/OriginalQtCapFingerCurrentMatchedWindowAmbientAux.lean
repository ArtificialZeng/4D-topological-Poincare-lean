import NativeWhitneyPipingWholeArcTubeCore
import ManifoldArcEuclideanCoordinates
import ManifoldArcWholeMove

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingWholeArcTube
  (nativeWholeArcTubeRead nativeWhitneyPipingWholeArcTubeTarget_holds)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit arcSplit_axis manifoldAmbientWindow)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open CleanArcRealization (axis)

/-- The same physical arc has an ambient window restricted to the exact obstacle complement. -/
theorem ambient_window_of_fresh_piping_arc
    (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (β : ℂ → X) (p y : ℂ) (t₀ : ℝ) (Favoid : Set ℂ) (γ : ℝ → ℂ)
    (hArc : pipingArcAvoidanceRead D β p y t₀ Favoid γ)
    (hInterior : ∀ z ∈ complexLens, JFour.IsInteriorPoint (β z))
    (Q : Set X) (hQ : IsCompact Q) (hDisj : Disjoint Q ((β ∘ γ) '' Icc (0 : ℝ) 1)) :
    let Γ := β ∘ γ
    ∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (rArc : ℝ),
      nativeWholeArcTubeRead Γ Q Tarc rArc ∧
      ∃ Aw : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞,
        let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
        (Aw : (ℂ × ℂ) → X) = Araw ∧ (Aw.symm : X → (ℂ × ℂ)) = Araw.symm ∧
        Aw.source = Araw.source ∩ Araw ⁻¹' Qᶜ ∧ Aw.target = Araw.target ∩ Qᶜ ∧ Aw.target ⊆ Qᶜ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Aw.source ∧ Aw (axis t) = Γ t ∧
          Γ t ∈ Aw.target ∧ Aw.symm (Γ t) = axis t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Aw (axis s)) =ᶠ[𝓝 t] Γ) := by
  intro Γ
  obtain ⟨Tarc,rArc,hTube⟩ := nativeWhitneyPipingWholeArcTubeTarget_holds
    X ι S g R E i j D β p y t₀ Favoid γ hArc hInterior Q hQ hDisj
  have hTubeFields := hTube
  obtain ⟨hr,hTaxis,hTgerm,hTsource,_,_,_⟩ := hTubeFields
  let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
  let Aw := manifoldAmbientWindow Araw Qᶜ hQ.isClosed.isOpen_compl
  have hAxis (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Aw (axis t) = Γ t := by
    change Tarc (arcSplit (axis t)) = β (γ t)
    rw [arcSplit_axis]
    exact hTaxis t ht
  have hSource (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : axis t ∈ Aw.source := by
    refine ⟨⟨mem_univ _,?_⟩,?_⟩
    · change arcSplit (axis t) ∈ Tarc.source
      rw [arcSplit_axis]
      let q : ClosedArcTubeDomain rArc := ⟨⟨t,ht⟩,⟨0,mem_closedBall_self hr.le⟩⟩
      exact hTsource q
    · change Aw (axis t) ∈ Qᶜ
      rw [hAxis t ht]
      exact fun h => disjoint_left.mp hDisj h ⟨t,ht,rfl⟩
  refine ⟨Tarc,rArc,hTube,Aw,rfl,rfl,rfl,rfl,inter_subset_right,?_,?_⟩
  · intro t ht
    have hs := hSource t ht
    have he := hAxis t ht
    refine ⟨hs,he,?_,?_⟩
    · rw [← he]
      exact Aw.map_source hs
    · rw [← he]
      exact Aw.left_inv hs
  · intro t ht
    filter_upwards [hTgerm t ht] with u hu
    change Tarc (arcSplit (axis u)) = β (γ u)
    rw [arcSplit_axis]
    exact hu

end Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.ambient_window_of_fresh_piping_arc
