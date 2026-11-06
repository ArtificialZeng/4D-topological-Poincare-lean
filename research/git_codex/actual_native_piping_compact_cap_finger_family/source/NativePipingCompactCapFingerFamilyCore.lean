import NativePipingCompactCapFingerFamilyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Manifold
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativePipingCompactCapFingerFamily
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (exists_manifold_matched_radius_in_open)
open CoreReembedding
open ActualArcCassonTransport (startAxis exitAxis move_isDiffImmersionAt)

/-- On a source contained in the compact cap, the original coordinates are still
a partial homeomorphism when the domain is restricted to the cap subtype. -/
private def capSourceChart {K : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hK : e.source ⊆ K) (h0 : (0 : ℂ) ∈ e.target) : OpenPartialHomeomorph K ℂ := by
  classical
  let inv (z : ℂ) : K :=
    if hz : z ∈ e.target then ⟨e.symm z, hK (e.map_target hz)⟩
    else ⟨e.symm 0, hK (e.map_target h0)⟩
  have hInv (z : ℂ) (hz : z ∈ e.target) : (inv z : ℂ) = e.symm z := by
    simp [inv, hz]
  refine {
    toFun := fun x => e x.val
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := e.target
    map_source' := fun x hx => e.map_source hx
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target
    continuousOn_toFun := e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
    continuousOn_invFun := ?_ }
  · intro z hz
    change (inv z : ℂ) ∈ e.source
    rw [hInv z hz]
    exact e.map_target hz
  · intro x hx
    exact Subtype.ext ((hInv _ (e.map_source hx)).trans (e.left_inv hx))
  · intro z hz
    rw [hInv z hz, e.right_inv hz]
  · rw [continuousOn_iff_continuous_domRestrict]
    let originalInverse (z : e.target) : K := ⟨e.symm z, hK (e.map_target z.property)⟩
    have hContinuous : Continuous originalInverse := e.symm.continuousOn.mapsToRestrict
      (show MapsTo (e.symm : ℂ → ℂ) e.target K from fun z hz => hK (e.map_target hz))
    have hEq : e.target.domRestrict inv = originalInverse :=
      funext (fun z => Subtype.ext (hInv z z.property))
    exact hEq.symm ▸ hContinuous

theorem nativePipingCompactCapFingerFamilyTarget_holds : nativePipingCompactCapFingerFamilyTarget := by
  intro X _ _ _ _ R g
  dsimp only
  intro hg hRank hInterior a b ha0 hb0 haBall hbBall hab D hAxis hClean hStart hExit
  classical
  obtain ⟨Rsrc,hRsrc,r,hr,hRadius,hrOne,hBall,_,_,hTrace⟩ :=
    exists_manifold_matched_radius_in_open D hAxis (fun w => D (startAxis w)) (fun z => D (exitAxis z))
      (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _)
      (a.target ∩ b.target) (a.open_target.inter b.open_target) ⟨ha0,hb0⟩
  let K := closedBall (0 : ℂ) R
  let Pmove := a.symm '' closedBall (0 : ℂ) (4*r)
  have hBallA : closedBall (0 : ℂ) (4*r) ⊆ a.target := fun _ hz =>
    (hBall (closedBall_subset_closedBall hRadius.le hz)).1
  have hCompact : IsCompact Pmove :=
    (isCompact_closedBall _ _).image_of_continuousOn (a.symm.contMDiffOn.continuousOn.mono hBallA)
  have hMoveSource : Pmove ⊆ a.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact a.map_target (hBallA hz)
  have hTraceA (t : ℝ) (x : ℂ) (hx : x ∈ a.source) :
      StraightArcCassonMove.move r hr t (a x) ∈ D.source := by
    by_cases hn : ‖a x‖ ≤ 4*r
    · exact hTrace _ (StraightArcCassonMove.move_height_bounds r hr t (a x)) (a x) hn
    · rw [StraightArcCassonMove.move_fixed r hr t (le_of_not_ge hn)]
      exact (hStart x hx).1
  let H (t : ℝ) (x : ℂ) : X :=
    if x ∈ a.source then D (StraightArcCassonMove.move r hr t (a x)) else g x
  have hLocal (t : ℝ) (x : ℂ) (hx : x ∈ a.source) :
      H t x = D (StraightArcCassonMove.move r hr t (a x)) := by
    simp only [H, ite_eq_left hx]
  have hFixed (t : ℝ) : EqOn (H t) g Pmoveᶜ := by
    intro x hx
    by_cases ha : x ∈ a.source
    · have hNorm : 4*r ≤ ‖a x‖ := by
        apply le_of_not_gt
        intro hl
        exact hx ⟨a x, by simpa using hl.le, a.left_inv ha⟩
      rw [hLocal t x ha, StraightArcCassonMove.move_fixed r hr t hNorm]
      exact (hStart x ha).2.symm
    · simp only [H, ite_eq_right ha]
  have hZero : H 0 = g := by
    funext x
    by_cases hx : x ∈ a.source
    · rw [hLocal 0 x hx, StraightArcCassonMove.move_initial r hr (a x)]
      exact (hStart x hx).2.symm
    · exact hFixed 0 (fun h => hx (hMoveSource h))
  have hJoint : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) JFour ∞ (fun q : ℝ × ℂ => H q.1 q.2) := by
    rintro ⟨t,x⟩
    by_cases hx : x ∈ a.source
    · have ha : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ a x :=
        a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds hx)
      have hArg : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) ∞
          (fun q : ℝ × ℂ => (q.1,a q.2)) (t,x) :=
        contMDiffAt_fst.prodMk (ha.comp (t,x) contMDiffAt_snd)
      have hMove : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ × ℂ) ∞
          (fun q : ℝ × ℂ => StraightArcCassonMove.move r hr q.1 q.2) (t,a x) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (StraightArcCassonMove.contDiff_move r hr).contMDiff.contMDiffAt
      have hD : ContMDiffAt 𝓘(ℝ,ℂ × ℂ) JFour ∞ D (StraightArcCassonMove.move r hr t (a x)) :=
        D.contMDiffOn.contMDiffAt (D.open_source.mem_nhds (hTraceA t x hx))
      apply (hD.comp (t,x) (hMove.comp (t,x) hArg)).congr_of_eventuallyEq
      filter_upwards [(a.open_source.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' a.source from hx)] with q hq
      exact hLocal q.1 q.2 hq
    · have hxP : x ∉ Pmove := fun h => hx (hMoveSource h)
      apply (hg.contMDiffAt.comp (t,x) contMDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [(hCompact.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show (t,x) ∈ Prod.snd ⁻¹' Pmoveᶜ from hxP)] with q hq
      exact hFixed q.1 hq
  have hFull (t : ℝ) (x : ℂ) (hx : x ∈ K) :
      Injective (mfderiv 𝓘(ℝ,ℂ) JFour (H t) x) ∧ JFour.IsInteriorPoint (H t x) := by
    by_cases ha : x ∈ a.source
    · have haLocal := (PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ a ha).isDiffImmersionAt
        (by simp)
      have hGraph := (move_isDiffImmersionAt r hr t (a x)).comp haLocal
      have hDLocal := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,ℂ × ℂ) JFour ∞ D
        (hTraceA t x ha)
      have hImm := hGraph.comp_isLocalDiffeomorphAt_right hDLocal (by simp)
      have hActual : IsDiffImmersionAt 𝓘(ℝ,ℂ) JFour (H t) x := by
        apply hImm.congr
        filter_upwards [a.open_source.mem_nhds ha] with y hy
        exact hLocal t y hy
      refine ⟨hActual.mfderiv_injective, ?_⟩
      rw [hLocal t x ha]
      exact (hDLocal.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint
    · have hxP : x ∉ Pmove := fun h => ha (hMoveSource h)
      have hGerm : H t =ᶠ[nhds x] g := by
        filter_upwards [hCompact.isClosed.isOpen_compl.mem_nhds (show x ∈ Pmoveᶜ from hxP)]
          with y hy
        exact hFixed t hy
      refine ⟨?_, ?_⟩
      · rw [hGerm.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := JFour)]
        exact (tangentSpaceCast JFour (g x) (H t x)).injective.comp (hRank x hx)
      · rw [hFixed t hxP]
        exact hInterior x hx
  refine ⟨Rsrc,r,hr,Pmove,H,hRsrc,hRadius,hrOne,hBall,hTrace,rfl,hCompact,hMoveSource,
    hJoint,hZero,hFixed,hFull,fun t x hx => ⟨hTraceA t x hx,hLocal t x hx⟩,?_⟩
  let aK := capSourceChart (K := K) a.toOpenPartialHomeomorph
    (haBall.trans ball_subset_closedBall) ha0
  let bK := capSourceChart (K := K) b.toOpenPartialHomeomorph
    (hbBall.trans ball_subset_closedBall) hb0
  have hDisjoint : Disjoint aK.source bK.source :=
    Set.disjoint_left.2 (fun _ hza hzb => Set.disjoint_left.mp hab hza hzb)
  have hCleanK : (fun z : K => g z.val) ⁻¹' D.target ⊆ aK.source ∪ bK.source := fun z hz =>
    hClean ⟨z.property,hz⟩
  intro x hx y hy
  exact StraightArcWholeMove.whole_final_fibers aK bK D.toOpenPartialHomeomorph
    (fun z : K => g z.val) (fun z : K => H 1 z.val) r hr hDisjoint hCleanK
    (fun z hz => (hStart z hz).2) (fun z hz => (hExit z hz).2)
    (fun z hz => (hStart z hz).1) (fun z hz => (hExit z hz).1)
    (fun z hz => hTraceA 1 z hz) (fun z hz => hLocal 1 z hz)
    (fun z hz => hFixed 1 (fun h => hz (hMoveSource h))) ⟨x,hx⟩ ⟨y,hy⟩

end Poincare4D.ActualNativePipingCompactCapFingerFamily

#print axioms Poincare4D.ActualNativePipingCompactCapFingerFamily.nativePipingCompactCapFingerFamilyTarget_holds
