import TruncatedC3Incidence

/-! # Same-map interface (integration `e38a03ae7`): frozen target

This target concerns the LITERAL compact map `truncC3Map T w` of `5f3988c1a`, at the literal time `t₁ = 1/4`. It has
`OriginalSingleTorusIncidence` with:
- the ORIGINAL crossing source `crossingSource m s` at time `1/8`;
- the ORIGINAL phases `u = (crossingAngles s).1`, and `β = betaPt s` with `-(β : ℂ) = (crossingAngles s).2`
  (`neg_betaPt`).

`truncatedExtendedC3IncidenceTarget` (`516373f64`) is existential and hides that its witness is this canonical map. Its
type and every old definition are unchanged.

NOT claimed: native smoothness or transversality, the compact/local native sphere assembly (root), DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualTruncatedThirdCoreIncidence
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily ieMarkedChart fVal)

/-- **The frozen same-map target.** -/
def truncC3MapSingleTorusIncidenceTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    ActualPhaseLiftCompression.OriginalSingleTorusIncidence
      (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
      (ActualThirdCoreTrack.crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
      (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2))
      (truncC3Map T w)
      (Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩,
        ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)),
        t₁_gt.le⟩)

theorem truncC3MapSingleTorusIncidenceExactRaw (h : truncC3MapSingleTorusIncidenceTarget) :
    truncC3MapSingleTorusIncidenceTarget := h

end Poincare4D.ActualTruncatedThirdCoreIncidence

#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3MapSingleTorusIncidenceTarget
