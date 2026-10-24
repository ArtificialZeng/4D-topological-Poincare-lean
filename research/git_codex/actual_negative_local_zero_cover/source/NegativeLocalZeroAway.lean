import NegativeLocalZeroUniform

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)
open ActualChildBoundaryPieceCover (crossIndex)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualFullLocalArcFormula
open ManifoldRelativeImmersion (IPlane JFour)

def coverAt (T:LevelTree) (w:Vertex T 2) (τ₀:ℝ) : Prop :=
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  ∃ δ:ℝ,0<δ ∧ δ<t₁ ∧ δ<τ₀ ∧ τ₀+δ<1/2 ∧
    ∃(n:ℕ)(e:Fin n → ℂ → ieSet T (T.children 1 w).1)(K:Fin n→Set ℂ),
      (∀i,ContMDiff IPlane JFour ∞ (e i)) ∧ (∀i,IsCompact (K i)) ∧
      ∀t:I,(t:ℝ)≤δ→∀τ:ℝ,|τ-τ₀|≤δ→∀ht:(t:ℝ)≤t₁,
        truncC3Map T w (Sum.inr ⟨(t,
          (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ:loopCircle)),ht⟩)∈⋃i,e i '' K i

def openPieceDomain (inner right:Bool) : Set ℝ :=
  if inner then {τ | Real.pi/2<arcLongitudinal true τ ∧ arcLongitudinal true τ<3*Real.pi/2}
  else if right then {τ | 3*Real.pi/2<arcLongitudinal true τ} else {τ | arcLongitudinal true τ<Real.pi/2}

theorem openPieceDomain_open (inner right:Bool) : IsOpen (openPieceDomain inner right) := by
  have hc:Continuous (arcLongitudinal true):=by unfold arcLongitudinal;fun_prop
  cases inner <;> cases right
  · exact isOpen_lt hc continuous_const
  · exact isOpen_lt continuous_const hc
  · exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  · exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem openPieceDomain_sub (inner right:Bool) {τ:ℝ} (hτ:τ∈openPieceDomain inner right):
    pieceDomain inner right τ := by
  cases inner <;> cases right
  · exact hτ.le
  · exact hτ.le
  · exact ⟨hτ.1.le,hτ.2.le⟩
  · exact ⟨hτ.1.le,hτ.2.le⟩

theorem openPieceDomain_ne (inner right:Bool) {τ:ℝ} (hτ:τ∈openPieceDomain inner right):
    arcLongitudinal true τ-Real.pi/2≠0 ∧ arcLongitudinal true τ-3*Real.pi/2≠0 := by
  have hπ:=Real.pi_pos
  cases inner <;> cases right
  · change arcLongitudinal true τ<Real.pi/2 at hτ
    constructor <;> linarith
  · change 3*Real.pi/2<arcLongitudinal true τ at hτ
    constructor <;> linarith
  · change Real.pi/2<arcLongitudinal true τ ∧ arcLongitudinal true τ<3*Real.pi/2 at hτ
    constructor <;> linarith[hτ.1,hτ.2]
  · change Real.pi/2<arcLongitudinal true τ ∧ arcLongitudinal true τ<3*Real.pi/2 at hτ
    constructor <;> linarith[hτ.1,hτ.2]

theorem arcPair_zero_difference (τ:ℝ): (arcPair 0 τ).2-(arcPair 0 τ).1=arcLongitudinal true τ := by
  simp only [arcPair,add_zero,one_mul,arcCoordinates,ActualC3NegativeCornerFormula.localCoordinates_true_axis]
  ring

/-- Every original open piece away from either phase corner already has a
smooth local parameter plane through t=0. Actual source membership and the
closed time-angle rectangle are produced here. -/
theorem away_cover (T:LevelTree) (w:Vertex T 2)
    (hk:T.sign 1 (T.children 1 w).1 (T.children 1 w).2=true)
    (τ₀:ℝ) (hτ₀:τ₀∈Ioo (0:ℝ) (1/2)) (inner right:Bool)
    (hpiece:τ₀∈openPieceDomain inner right) : coverAt T w τ₀ := by
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  let c:LCentre T w:=⟨(τ₀,0),hτ₀,by simpa using seamDelta_pos T w⟩
  let idx:=crossIndex T w c
  let P:=pieceParameter inner right
  let g:=piecePoint inner right
  let z₀:=P (0,τ₀)
  let U:Set ℂ:={z | (phasePair inner right z.re).2-(phasePair inner right z.re).1-Real.pi/2≠0 ∧
    (phasePair inner right z.re).2-(phasePair inner right z.re).1-3*Real.pi/2≠0}
  have hp:Continuous (fun z:ℂ=>(phasePair inner right z.re).2-(phasePair inner right z.re).1):=
    (((phasePair_smooth inner right).continuous.comp Complex.continuous_re).snd).sub
      (((phasePair_smooth inner right).continuous.comp Complex.continuous_re).fst)
  have hU:IsOpen U:=(isOpen_ne.preimage (hp.sub continuous_const)).inter
    (isOpen_ne.preimage (hp.sub continuous_const))
  have hz:z₀∈U := by
    change (phasePair inner right (pieceK inner right (0,τ₀))).2-
        (phasePair inner right (pieceK inner right (0,τ₀))).1-Real.pi/2≠0 ∧
        (phasePair inner right (pieceK inner right (0,τ₀))).2-
        (phasePair inner right (pieceK inner right (0,τ₀))).1-3*Real.pi/2≠0
    rw[piecePair_eq inner right 0 τ₀ (openPieceDomain_sub _ _ hpiece),arcPair_zero_difference]
    exact openPieceDomain_ne _ _ hpiece
  have hc:g z₀∈fSrc T (T.children 1 w).1 idx := by
    change piecePoint inner right (pieceParameter inner right (0,τ₀))∈_
    rw[piecePoint_parameter inner right (0,τ₀) (openPieceDomain_sub _ _ hpiece),arcQ_zero]
    exact centre_mem c
  obtain ⟨r,hr,e,he,heq⟩:=local_native_piece T w idx g (continuous_piecePoint _ _) U hU
    (fun z hz=>piecePoint_smooth _ _ z hz.1 hz.2) z₀ hz hc
  let V:Set (ℝ×ℝ):=P ⁻¹' ball z₀ r ∩ Prod.snd ⁻¹' openPieceDomain inner right
  have hV:IsOpen V:=(isOpen_ball.preimage (continuous_pieceParameter _ _)).inter
    ((openPieceDomain_open _ _).preimage continuous_snd)
  have hv:(0,τ₀)∈V:=⟨mem_ball_self hr,hpiece⟩
  obtain ⟨δ,hδ,hδt,hδτ,hδτ',hrect⟩:=rectangle_in_open τ₀ hτ₀ V hV hv
  refine ⟨δ,hδ,hδt,hδτ,hδτ',1,(fun _=>e),(fun _=>closedBall z₀ r),(fun _=>he),
    (fun _=>isCompact_closedBall _ _),?_⟩
  intro t ht τ hτ htrunc
  have hx:=hrect (t:ℝ) τ t.2.1 ht hτ
  have hP:P ((t:ℝ),τ)∈closedBall z₀ r:=ball_subset_closedBall hx.1
  obtain ⟨hm,hem⟩:=heq _ hP
  have hpoint:g (P ((t:ℝ),τ))=arcQ ((t:ℝ),τ):=
    piecePoint_parameter _ _ _ (openPieceDomain_sub _ _ hx.2)
  have hangle:τ∈Icc (0:ℝ) (1/2):=by
    have ha:=abs_le.mp hτ
    constructor <;> linarith[ha.1,ha.2]
  have hread:=original_readout T w hk c t τ hangle htrunc (g (P ((t:ℝ),τ)))
    (by rw[hpoint];exact neg_nonpos.mpr (arcDepth_nonneg _ _ t.2.1))
    (by rw[hpoint];exact arcQ_realization _ _) hm
  exact mem_iUnion.mpr ⟨0,⟨P ((t:ℝ),τ),hP,hem.trans hread⟩⟩
end Poincare4D.ActualNegativeLocalZeroCover
