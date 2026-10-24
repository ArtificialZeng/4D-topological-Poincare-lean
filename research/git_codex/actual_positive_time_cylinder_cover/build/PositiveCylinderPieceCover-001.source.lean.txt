import PositiveCylinderPieceReadout
import PositiveCylinderOutsideCover
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualFullLocalArcFormula
open ActualLocalTrackBranchReadout (branchIndex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane ICoord JFour)

def pieceSet (ε : ℝ) (s : Bool) (p : Fin 3) : Set ℂ :=
  paramRect ε 0 (1/2) ∩ {z | pieceCondition s p z.im}

theorem pieceSet_compact (ε : ℝ) (s : Bool) (p : Fin 3) : IsCompact (pieceSet ε s p) := by
  apply (paramRect_compact ε 0 (1/2)).inter_right
  have h := (longitudinal_smooth s).continuous
  fin_cases p
  · exact isClosed_le h continuous_const
  · exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)
  · exact isClosed_le continuous_const h

/-- Compact coverage of every closed phase, for the original sign and original
circle parameter, using the actual parent port selected by its small radius. -/
theorem piece_compact_cover (T : LevelTree) (w : Vertex T 2) (ε : ℝ) (hε : 0 < ε) (p : Fin 3) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      ∀ x ∈ pieceSet ε (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p,
        paramTrack T w x ∈ ⋃ i, e i '' L i := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let idx := branchIndex T w (piecePort p)
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) idx
  have hs : ∀ x ∈ pieceSet ε (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) p,
      pieceCoord T w p x ∈ φ.source := by
    intro x hx
    obtain ⟨ht0,ht1,ht,hc⟩ := paramRect_time hε hx.1
    rw [lChartDiffeo_source]
    exact piece_mem_wSrc T w p ⟨x.re,ht⟩ x.im ht0 ht1 hx.1.2 hx.2
  obtain ⟨n,e,L,he,hL,hcover⟩ := ActualCompactChartPieceCover.chartCompactPieceCoverTarget_holds
    (ieSet T (T.children 1 w).1) φ (pieceCoord T w p) (pieceCoord_smooth T w p)
    _ (pieceSet_compact ε _ p) hs
  refine ⟨n,e,L,he,hL,?_⟩
  intro x hx
  obtain ⟨i,hi,hei⟩ := hcover x hx
  refine mem_iUnion.mpr ⟨i,x,hi,hei.trans ?_⟩
  obtain ⟨ht0,ht1,ht,hc⟩ := paramRect_time hε hx.1
  have hm := piece_mem_wSrc T w p ⟨x.re,ht⟩ x.im ht0 ht1 hx.1.2 hx.2
  rw [paramTrack_eq T w x ht hc]
  rw [lChartDiffeo_apply (ieFamily T (T.children 1 w).1) idx _ hm]
  apply Subtype.ext
  apply Subtype.ext
  exact (piece_block_readout T w p ⟨x.re,ht⟩ x.im ht0 ht1 hx.1.2 hx.2).choose_spec
end Poincare4D.ActualPositiveTimeCylinderCover
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.piece_compact_cover
