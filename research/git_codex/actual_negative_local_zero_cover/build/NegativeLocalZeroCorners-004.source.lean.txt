import NegativeLocalZeroAway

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
open ThreeStageSmoothAtlas BoundaryPeriodicLocal
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)
open ActualChildBoundaryPieceCover (crossIndex)
open ActualNegativeCornerBlowup ActualFullLocalArcFormula
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ManifoldRelativeImmersion (IPlane JFour)

theorem corner_plane_cover (T:LevelTree) (w:Vertex T 2) (c:LCentre T w)
    (inner right:Bool) (hz:∀A:ℝ,blowupPlane inner right (⟨0,A⟩:ℂ)=((c.1.1:ℂ),c.1.2)):
    letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃r:ℝ,0<r ∧ r≤Real.pi/8 ∧
      ∃(n:ℕ)(e:Fin n → ℂ → ieSet T (T.children 1 w).1)(K:Fin n→Set ℂ),
        (∀i,ContMDiff IPlane JFour ∞ (e i)) ∧ (∀i,IsCompact (K i)) ∧
        ∀R A:ℝ,0≤R→R≤r→A∈Icc (0:ℝ) (Real.pi/2)→
          ∃hm:blowupPlane inner right (⟨R,A⟩:ℂ)∈fSrc T (T.children 1 w).1 (crossIndex T w c),
            fMap T (T.children 1 w).1 (crossIndex T w c) ⟨blowupPlane inner right (⟨R,A⟩:ℂ),hm⟩∈⋃i,e i '' K i := by
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨r,hr,hrπ,hsrc⟩:=corner_uniform_source T w c inner right hz
  let C:Set ℂ:=Complex.equivRealProdCLM.symm '' (Icc (0:ℝ) r ×ˢ Icc (0:ℝ) (Real.pi/2))
  have hC:IsCompact C:=(isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hCs:∀z∈C,blowupPlane inner right z∈fSrc T (T.children 1 w).1 (crossIndex T w c):=by
    rintro _ ⟨⟨R,A⟩,hRA,rfl⟩
    exact hsrc R A hRA.1.1 hRA.1.2 hRA.2
  obtain ⟨n,e,K,he,hK,hcover,_⟩:=ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds
    T (T.children 1 w).1 (crossIndex T w c) (blowupPlane inner right) (blowupPlane_smooth _ _) C hC hCs
  refine ⟨r,hr,hrπ,n,e,K,he,hK,?_⟩
  intro R A hR hR' hA
  have hzC:(⟨R,A⟩:ℂ)∈C:=⟨(R,A),⟨⟨hR,hR'⟩,hA⟩,rfl⟩
  have hm:=hsrc R A hR hR' hA
  refine ⟨hm,?_⟩
  obtain ⟨i,hi,heq⟩:=hcover _ hzC hm
  exact mem_iUnion.mpr ⟨i,⟨(⟨R,A⟩:ℂ),hi,heq⟩⟩

theorem adjacent_piece (right:Bool) (τ:ℝ)
    (h:if right then Real.pi/2<arcLongitudinal true τ else arcLongitudinal true τ<3*Real.pi/2):
    ∃inner:Bool,pieceDomain inner right τ := by
  cases right
  · by_cases hL:arcLongitudinal true τ≤Real.pi/2
    · exact ⟨false,hL⟩
    · exact ⟨true,le_of_lt (lt_of_not_ge hL),h.le⟩
  · by_cases hL:3*Real.pi/2≤arcLongitudinal true τ
    · exact ⟨false,hL⟩
    · exact ⟨true,h.le,le_of_lt (lt_of_not_ge hL)⟩

/-- Both actual phase corners, including the whole R=0 angular fibre, produce
finite native plane covers of a positive closed original time-angle rectangle. -/
theorem corner_cover (T:LevelTree) (w:Vertex T 2)
    (hk:T.sign 1 (T.children 1 w).1 (T.children 1 w).2=true)
    (τ₀:ℝ) (hτ₀:τ₀∈Ioo (0:ℝ) (1/2)) (right:Bool)
    (hcorner:arcLongitudinal true τ₀=(if right then 3*Real.pi/2 else Real.pi/2)):
    coverAt T w τ₀ := by
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  let c:LCentre T w:=⟨(τ₀,0),hτ₀,by simpa using seamDelta_pos T w⟩
  have hz (inner:Bool) (A:ℝ):blowupPlane inner right (⟨0,A⟩:ℂ)=((c.1.1:ℂ),c.1.2):=by
    rw[blowupPlane_zero]
    have he:((if right then 3*Real.pi/2 else Real.pi/2)-leftParameter true)/
        (rightParameter true-leftParameter true)/2=τ₀ := by
      rw[←hcorner,arcLongitudinal_eq]
      have hn:rightParameter true-leftParameter true≠0:=ne_of_gt (right_sub_left_pos true)
      field_simp
      ring
    rw[he]
    rfl
  have hall (inner:Bool):=corner_plane_cover T w c inner right (hz inner)
  choose r hr hrπ n e K he hK hcover using hall
  have hzero (inner:Bool):pieceK inner right (0,τ₀)+arcDepth 0 τ₀=0:=by
    rw[arcDepth_zero]
    cases inner <;> cases right <;> simp [pieceK,hcorner]
  let O:Set ℝ:=if right then {τ | Real.pi/2<arcLongitudinal true τ} else {τ | arcLongitudinal true τ<3*Real.pi/2}
  have hL:Continuous (arcLongitudinal true):=by unfold arcLongitudinal;fun_prop
  have hO:IsOpen O:=by cases right <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  have hτO:τ₀∈O:=by cases right <;> dsimp[O] <;> rw[hcorner] <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith[Real.pi_pos]
  let V:Set (ℝ×ℝ):={x | pieceK false right x+arcDepth x.1 x.2<r false} ∩
    {x | pieceK true right x+arcDepth x.1 x.2<r true} ∩ Prod.snd ⁻¹' O
  have hV:IsOpen V:=((isOpen_lt ((continuous_pieceK _ _).add continuous_arcDepth) continuous_const).inter
    (isOpen_lt ((continuous_pieceK _ _).add continuous_arcDepth) continuous_const)).inter (hO.preimage continuous_snd)
  have hv:(0,τ₀)∈V:=⟨⟨by
    change pieceK false right (0,τ₀)+arcDepth 0 τ₀<r false
    rw[hzero];exact hr false,by
    change pieceK true right (0,τ₀)+arcDepth 0 τ₀<r true
    rw[hzero];exact hr true⟩,hτO⟩
  obtain ⟨δ,hδ,hδt,hδτ,hδτ',hrect⟩:=rectangle_in_open τ₀ hτ₀ V hV hv
  let N:=Σi:Bool,Fin (n i)
  let ix:Fin (Fintype.card N)→N:=(Fintype.equivFin N).symm
  let E:Fin (Fintype.card N) → ℂ → ieSet T (T.children 1 w).1:=fun j=>e (ix j).1 (ix j).2
  let L:Fin (Fintype.card N)→Set ℂ:=fun j=>K (ix j).1 (ix j).2
  refine ⟨δ,hδ,hδt,hδτ,hδτ',Fintype.card N,E,L,(fun j=>he (ix j).1 (ix j).2),
    (fun j=>hK (ix j).1 (ix j).2),?_⟩
  intro t ht τ hτ htrunc
  have hx:=hrect (t:ℝ) τ t.2.1 ht hτ
  obtain ⟨inner,hdom⟩:=adjacent_piece right τ (by cases right <;> simpa [O] using hx.2)
  have hsum:pieceK inner right ((t:ℝ),τ)+arcDepth (t:ℝ) τ<r inner:=by
    cases inner
    · exact hx.1.1
    · exact hx.1.2
  obtain ⟨R,A,hR,hA,hkR,hdR,_,hRb⟩:=exists_quadrant_parameters (pieceK inner right ((t:ℝ),τ))
    (arcDepth (t:ℝ) τ) (pieceK_nonneg _ _ _ _ t.2.1 hdom) (arcDepth_nonneg _ _ t.2.1)
  have hRr:R≤r inner:=(hRb.trans_lt hsum).le
  obtain ⟨hm,hcov⟩:=hcover inner R A hR hRr hA
  have hpoint:=blowupPlane_parameter inner right ((t:ℝ),τ) hdom R A hR (hRr.trans (hrπ inner)) hkR hdR
  have hangle:τ∈Icc (0:ℝ) (1/2):=by
    have ha:=abs_le.mp hτ
    constructor <;> linarith[ha.1,ha.2]
  have hread:=original_readout T w hk c t τ hangle htrunc (blowupPlane inner right (⟨R,A⟩:ℂ))
    (by rw[hpoint];exact neg_nonpos.mpr (arcDepth_nonneg _ _ t.2.1))
    (by rw[hpoint];exact arcQ_realization _ _) hm
  obtain ⟨j,z,hzK,hzE⟩:=mem_iUnion.mp hcov
  let k:Fin (Fintype.card N):=(Fintype.equivFin N) ⟨inner,j⟩
  have hix : ix k = (⟨inner,j⟩ : N) := Equiv.symm_apply_apply (Fintype.equivFin N) _
  apply mem_iUnion.mpr
  refine ⟨k,z,?_,?_⟩
  · change z∈K (ix k).1 (ix k).2
    exact (congrArg (fun a:N=>z∈K a.1 a.2) hix).mpr hzK
  · change e (ix k).1 (ix k).2 z=_
    exact (congrArg (fun a:N=>e a.1 a.2 z) hix).trans (hzE.trans hread)
end Poincare4D.ActualNegativeLocalZeroCover
