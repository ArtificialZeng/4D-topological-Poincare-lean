import NativePipingCompactCapClearanceLiteral
import NativePipingCompactCapFingerFamilyCore

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology Manifold
open scoped ContDiff Manifold

namespace Poincare4D.ActualNativePipingCompactCapClearance
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativePipingCompactCapFingerFamily (nativePipingCompactCapFingerFamilyTarget_holds)
open CoreReembedding

theorem nativePipingCompactCapClearanceTarget_holds : nativePipingCompactCapClearanceTarget := by
  intro X _ _ _ _ R g K hg hRank hInterior a b ha₀ hb₀ haBall hbBall hab
    D hAxis hClean hStart hExit β p y Q hLens _hp hy _hOriginalHit hOldUnique hQ
  obtain ⟨Rsrc,r,hr,Pmove,H,hRsrc,hRadius,hrOne,hBall,hTrace,hPmove,hCompact,hSupport,
    hSmooth,hZero,hFixed,hRankInterior,hLocal,hFibers⟩ :=
    nativePipingCompactCapFingerFamilyTarget_holds X R g hg hRank hInterior
      a b ha₀ hb₀ haBall hbBall hab D hAxis hClean hStart hExit
  have hOutside (t : ℝ) (x : ℂ) (hx : x ∉ a.source) : H t x = g x :=
    hFixed t (fun h => hx (hSupport h))
  have hClear (x : ℂ) (_hx : x ∈ K) (z : ℂ) (hz : z ∈ complexLens) :
      H 1 x = β z ↔ x ∉ a.source ∧ g x = β z :=
    StraightArcWholeMove.whole_final_disk_intersections a.toOpenPartialHomeomorph
      D.toOpenPartialHomeomorph g (H 1) (fun w : complexLens => β w.val) r hr
      (fun w hw => hLens w.val w.property hw)
      (fun w hw => (hLocal 1 w hw).1) (fun w hw => (hLocal 1 w hw).2)
      (hOutside 1) x ⟨z,hz⟩
  have hDelete :
      {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = H 1 q.2} =
        {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β q.1 = g q.2} \ {(p,y)} := by
    ext q
    obtain ⟨z,x⟩ := q
    change (z ∈ interior complexLens ∧ x ∈ K ∧ β z = H 1 x) ↔
      (z ∈ interior complexLens ∧ x ∈ K ∧ β z = g x) ∧ (z,x) ∉ ({(p,y)} : Set (ℂ × ℂ))
    constructor
    · rintro ⟨hz,hx,he⟩
      obtain ⟨hOutsideSource,hOld⟩ := (hClear x hx z (interior_subset hz)).1 he.symm
      refine ⟨⟨hz,hx,hOld.symm⟩,?_⟩
      intro hPair
      have hxy : x = y := congrArg Prod.snd (mem_singleton_iff.mp hPair)
      exact hOutsideSource (hxy.symm ▸ hy.1)
    · rintro ⟨⟨hz,hx,hOld⟩,hPair⟩
      have hxOutside : x ∉ a.source := by
        intro hxa
        obtain ⟨hzp,hxy⟩ := hOldUnique z hz x ⟨hxa,hx⟩ hOld
        exact hPair (mem_singleton_iff.mpr (Prod.ext hzp hxy))
      exact ⟨hz,hx,((hClear x hx z (interior_subset hz)).2 ⟨hxOutside,hOld.symm⟩).symm⟩
  have hMovedClear (t : ℝ) (x : ℂ) (hx : x ∈ a.source) : H t x ∉ Q := by
    obtain ⟨hTraceX,hRead⟩ := hLocal t x hx
    have hD : H t x ∈ D.target := hRead.symm ▸ D.map_source hTraceX
    exact hQ hD
  have hOldClear (x : ℂ) (hx : x ∈ a.source) : g x ∉ Q := by
    obtain ⟨hStartX,hRead⟩ := hStart x hx
    have hD : g x ∈ D.target := hRead.symm ▸ D.map_source hStartX
    exact hQ hD
  have hFixedOnQ (t : ℝ) (x : ℂ) (hx : H t x ∈ Q ∨ g x ∈ Q) : H t x = g x :=
    hOutside t x (fun hxa => hx.elim (hMovedClear t x hxa) (hOldClear x hxa))
  have hProtect (t : ℝ) : Disjoint ((H t) '' Pmove) Q ∧
      K ∩ (H t) ⁻¹' Q = K ∩ g ⁻¹' Q ∧ ((H t) '' K) ∩ Q = (g '' K) ∩ Q := by
    refine ⟨Set.disjoint_left.2 ?_,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hMovedClear t x (hSupport hx)
    · ext x
      change (x ∈ K ∧ H t x ∈ Q) ↔ x ∈ K ∧ g x ∈ Q
      exact ⟨fun ⟨hx,hq⟩ => ⟨hx,hFixedOnQ t x (Or.inl hq) ▸ hq⟩,
        fun ⟨hx,hq⟩ => ⟨hx,(hFixedOnQ t x (Or.inr hq)).symm ▸ hq⟩⟩
    · ext z
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hq⟩
        exact ⟨⟨x,hx,(hFixedOnQ t x (Or.inl hq)).symm⟩,hq⟩
      · rintro ⟨⟨x,hx,rfl⟩,hq⟩
        exact ⟨⟨x,hx,hFixedOnQ t x (Or.inr hq)⟩,hq⟩
  exact ⟨Rsrc,r,hr,Pmove,H,hRsrc,hRadius,hrOne,hBall,hTrace,hPmove,hCompact,hSupport,
    hSmooth,hZero,hFixed,hRankInterior,hLocal,hFibers,hClear,hDelete,hProtect⟩

end Poincare4D.ActualNativePipingCompactCapClearance

#print axioms Poincare4D.ActualNativePipingCompactCapClearance.nativePipingCompactCapClearanceTarget_holds
