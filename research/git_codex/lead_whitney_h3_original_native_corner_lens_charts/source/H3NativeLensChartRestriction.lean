import H3NativeLensCornersRaw

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open Poincare4D.H3.OriginalCorner (IFour Four)

namespace Poincare4D.H3.OriginalNativeLens

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  (old : PartialDiffeomorph IFour JFour Four X ∞) {r : ℝ}

theorem polydisk_open : IsOpen (polydisk r) := isOpen_ball.prod isOpen_ball

private def restricted (h : polydisk r ⊆ old.source) :
    PartialDiffeomorph IFour JFour Four X ∞ := by
  let e := old.toOpenPartialHomeomorph.restr (polydisk r)
  have hs : e.source = polydisk r := by
    rw [old.toOpenPartialHomeomorph.restr_source' _ polydisk_open]
    exact inter_eq_right.mpr h
  have ht : e.target = old '' polydisk r := by
    rw [← e.image_source_eq_target, hs]
    rfl
  exact { toPartialEquiv := e.toPartialEquiv
          open_source := e.open_source
          open_target := e.open_target
          contMDiffOn_toFun := by
            change ContMDiffOn IFour JFour ∞ old e.source
            rw [hs]
            exact old.contMDiffOn.mono h
          contMDiffOn_invFun := by
            change ContMDiffOn JFour IFour ∞ old.symm e.target
            rw [ht]
            exact old.symm.contMDiffOn.mono (image_subset_iff.mpr (old.mapsTo.mono_left h)) }

def lensChart (h : polydisk r ⊆ old.source) :
    PartialDiffeomorph JFour CornerModel X (E2 × E2) ∞ :=
  (restricted old h).symm.trans swappedCoordinates.toDiffeomorph.toPartialDiffeomorph

theorem lensChart_source (h : polydisk r ⊆ old.source) :
    (lensChart old h).source = old '' polydisk r := by
  change ((restricted old h).target ∩ (restricted old h).symm ⁻¹' (univ : Set Four)) = _
  rw [preimage_univ, inter_univ, ← (restricted old h).toPartialEquiv.image_source_eq_target]
  change old '' (old.toOpenPartialHomeomorph.restr (polydisk r)).source = _
  rw [old.toOpenPartialHomeomorph.restr_source' _ polydisk_open]
  congr 1
  exact inter_eq_right.mpr h

theorem lensChart_apply (h : polydisk r ⊆ old.source) (x : X) :
    lensChart old h x = swappedCoordinates (old.symm x) := rfl

theorem lensChart_inv (h : polydisk r ⊆ old.source) (z : E2 × E2) :
    (lensChart old h).symm z = old (swappedCoordinates.symm z) := rfl

theorem lensChart_read (h : polydisk r ⊆ old.source) {z : Four} (hz : z ∈ polydisk r) :
    lensChart old h (old z) = swappedCoordinates z := by
  rw [lensChart_apply]
  exact congrArg swappedCoordinates (old.left_inv (h hz))

theorem lensChart_target (h : polydisk r ⊆ old.source) :
    (lensChart old h).target = swappedCoordinates '' polydisk r := by
  rw [← (lensChart old h).toPartialEquiv.image_source_eq_target, lensChart_source]
  ext z
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (lensChart_read old h hv).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨old v, ⟨v, hv, rfl⟩, lensChart_read old h hv⟩

end Poincare4D.H3.OriginalNativeLens
