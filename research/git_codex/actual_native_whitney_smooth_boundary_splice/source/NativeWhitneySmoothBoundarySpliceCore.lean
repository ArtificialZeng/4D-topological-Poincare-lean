import NativeWhitneySmoothEdgeSpliceCore
import NativeWhitneySignedFrontierLoopCore

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneySmoothBoundarySplice
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (diam upper)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgePasteStart signedEdgePasteFinish signedEdgeConvex signedEdgePaste)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalPureLeftEnd)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase lowerFrontier upperFrontier
  native_linear_combination_continuous frontierTime frontier_mem_lens)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal NativePullback nativeQuotient_continuous)
open ActualNativeWhitneySignedFrontierLoop (nativeWhitneySignedFrontierLoopTarget_holds)

theorem nativeWhitneySmoothBoundarySpliceTarget_holds : nativeWhitneySmoothBoundarySpliceTarget := by
  intro X ι _ _ _ _ S g R E i j D hBlend hGerms
  let edge (side : Bool) : unitInterval → Frontier := if side then upperFrontier else lowerFrontier
  let old (side : Bool) := signedEdgePaste D.η (originalSpliceLeft D side)
    (originalSpliceMiddle D side) (originalSpliceRight D side)
  let new (side : Bool) := originalSmoothSplice D side
  have hSource (side : Bool) (t : unitInterval) :
      signedSpliceSource side t.val = (frontierBase (edge side t)).val := by
    cases side
    · change planeCoordinates.symm (seamEdgeChart false (t.val,0)) = planeCoordinates.symm (diam t.val)
      rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t.val]
      simp
    · change planeCoordinates.symm (seamEdgeChart true (t.val,0)) = planeCoordinates.symm (upper t.val)
      rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).2.2 t.val]
      simp
  have hOldLift (side : Bool) (t : unitInterval) : (D.lift (edge side t) : VFour) = old side t.val := by
    cases side
    · exact (D.literalEdges t).1
    · exact (D.literalEdges t).2
  have hOldNZ (side : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      signedSpliceQuotientNonzero D.β side t (old side t) := by
    let u : unitInterval := ⟨t,ht⟩
    let nz (x : ℂ) : Prop := (Submodule.Quotient.mk (old side t) : DiskNormalQuotient D.β x) ≠ 0
    have h : nz (frontierBase (edge side u)) := by
      change (Submodule.Quotient.mk (old side u.val) : DiskNormalQuotient D.β
        (frontierBase (edge side u))) ≠ 0
      rw [← hOldLift side u]
      exact D.quotientNonzero _
    change nz (signedSpliceSource side u.val)
    rw [hSource side u]
    exact h
  have hEdge (side : Bool) := nativeWhitneySmoothEdgeSpliceTarget_holds X D.β side D.η
    (originalSpliceLeft D side) (originalSpliceMiddle D side) (originalSpliceRight D side)
    D.etaPos D.etaSmall (hOldNZ side) (hBlend side) (hGerms side)
  have hNewOld (side : Bool) (t : ℝ) (ht : t ∈ smoothSpliceFixedRegion D.η) :
      new side t = old side t :=
    (((hEdge side).2.2.2.1 t).2).symm.trans ((hEdge side).2.2.1 1 ht)
  let w (side : Bool) (t : unitInterval) : TangentSpace JFour (D.β (frontierBase (edge side t))) :=
    new side t.val
  let U (side : Bool) (t : unitInterval) : TangentBundle JFour X :=
    ⟨D.β (frontierBase (edge side t)),w side t⟩
  have hU (side : Bool) : Continuous (U side) := by
    have hOn : ContinuousOn (signedSpliceNative D.β side (new side)) (Icc (0 : ℝ) 1) :=
      fun t ht => ((hEdge side).1 t ht).continuousAt.continuousWithinAt
    have h := continuousOn_iff_continuous_domRestrict.mp hOn
    refine h.congr ?_
    intro t
    change (⟨D.β (signedSpliceSource side t.val),new side t.val⟩ : TangentBundle JFour X) = U side t
    rw [hSource side t]
  have ha : 0 ≤ signedEdgePasteStart D.η := by
    unfold signedEdgePasteStart originalJetLower originalPureLeftEnd
    linarith [D.etaPos]
  have hT₀ : (0 : ℝ) ∈ smoothSpliceFixedRegion D.η := Or.inl (Or.inl ⟨le_rfl,ha⟩)
  have hT₁ : (1 : ℝ) ∈ smoothSpliceFixedRegion D.η := Or.inr ⟨by linarith,le_rfl⟩
  let oldNative (p : Frontier) : TangentBundle JFour X := ⟨D.β (frontierBase p),D.lift p⟩
  have hUOld (side : Bool) (t : unitInterval) (ht : t.val ∈ smoothSpliceFixedRegion D.η) :
      U side t = oldNative (edge side t) :=
    congrArg (fun a : VFour => (⟨D.β (frontierBase (edge side t)),a⟩ : TangentBundle JFour X))
      ((hNewOld side t.val ht).trans (hOldLift side t).symm)
  have hPoint₀ : edge false 0 = edge true 0 := by
    apply Subtype.ext
    change diam 0 = upper 0
    simp [WholeWhitneyCollar.diam,upper]
  have hPoint₁ : edge false 1 = edge true 1 := by
    apply Subtype.ext
    change diam 1 = upper 1
    simp [WholeWhitneyCollar.diam,upper]
  have hEnd₀ : U false 0 = U true 0 :=
    (hUOld false 0 hT₀).trans ((congrArg oldNative hPoint₀).trans (hUOld true 0 hT₀).symm)
  have hEnd₁ : U false 1 = U true 1 :=
    (hUOld false 1 hT₁).trans ((congrArg oldNative hPoint₁).trans (hUOld true 1 hT₁).symm)
  have hNewNZ (side : Bool) (t : unitInterval) :
      (Submodule.Quotient.mk (w side t) : DiskNormalQuotient D.β (frontierBase (edge side t))) ≠ 0 := by
    let nz (x : ℂ) : Prop := (Submodule.Quotient.mk (new side t.val) : DiskNormalQuotient D.β x) ≠ 0
    have h := (hEdge side).2.2.2.2 1 ⟨zero_le_one,le_rfl⟩ t.val t.property
    rw [((hEdge side).2.2.2.1 t.val).2] at h
    have hn : nz (signedSpliceSource side t.val) := h
    exact (hSource side t) ▸ hn
  obtain ⟨v,_,_,_,hV,_,_,hVEdges,_,_,_⟩ :=
    nativeWhitneySignedFrontierLoopTarget_holds X D.β D.smooth D.B D.χ D.comparison
      (w false) (w true) (hU false) (hU true) hEnd₀ hEnd₁ (hNewNZ false) (hNewNZ true)
  have hVEdge (side : Bool) (t : unitInterval) : (v (edge side t) : VFour) = new side t.val := by
    cases side
    · exact (hVEdges t).1
    · exact (hVEdges t).2
  let Y := unitInterval × Frontier
  let a (q : Y) : ℝ := q.1.val
  have haCont : Continuous a := continuous_subtype_val.comp continuous_fst
  have hNative : Continuous (fun q : Y =>
      (⟨D.β (frontierBase q.2),originalFrontierSpliceHomotopy D v q.1 q.2⟩ :
        TangentBundle JFour X)) :=
    native_linear_combination_continuous (fun q : Y => D.β (frontierBase q.2))
      (fun q => D.lift q.2) (fun q => v q.2) (fun q => 1-a q) a
      (D.nativeContinuous.comp continuous_snd) (hV.comp continuous_snd)
      (continuous_const.sub haCont) haCont
  have hBaseCont : Continuous frontierBase :=
    (planeCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hPull : Continuous (fun q : Y =>
      (⟨frontierBase q.2,originalFrontierSpliceHomotopy D v q.1 q.2⟩ :
        NativePullback D.β complexLens)) := by
    apply (inducing_pullbackTotalSpaceEmbedding VFour (TangentSpace JFour)
      (fun z : complexLens => D.β z)).continuous_iff.mpr
    exact (hBaseCont.comp continuous_snd).prodMk hNative
  have hQ : Continuous (fun q : Y =>
      (⟨frontierBase q.2,Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v q.1 q.2)⟩ :
        NormalTotal D.β complexLens)) :=
    (nativeQuotient_continuous D.β complexLens).comp hPull
  have hRead (side : Bool) (s t : unitInterval) :
      (originalFrontierSpliceHomotopy D v s (edge side t) : VFour) =
        signedSpliceHomotopy D.η (originalSpliceLeft D side) (originalSpliceMiddle D side)
          (originalSpliceRight D side) s.val t.val := by
    change signedEdgeConvex s.val (D.lift (edge side t)) (v (edge side t)) =
      signedEdgeConvex s.val (old side t.val) (new side t.val)
    rw [hOldLift side t,hVEdge side t]
  have hEdgeNZ (side : Bool) (s t : unitInterval) :
      (Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v s (edge side t)) :
        DiskNormalQuotient D.β (frontierBase (edge side t))) ≠ 0 := by
    rw [hRead side s t]
    let nz (x : ℂ) : Prop :=
      (Submodule.Quotient.mk (signedSpliceHomotopy D.η (originalSpliceLeft D side)
        (originalSpliceMiddle D side) (originalSpliceRight D side) s.val t.val) :
        DiskNormalQuotient D.β x) ≠ 0
    have h : nz (signedSpliceSource side t.val) :=
      (hEdge side).2.2.2.2 s.val s.property t.val t.property
    exact (hSource side t) ▸ h
  have hCover (p : Frontier) :
      p = edge false (frontierTime p) ∨ p = edge true (frontierTime p) := by
    have h := (CollarFillingInsertion.lens_frontier_iff ⟨p.val,frontier_mem_lens p⟩).mp p.property
    rcases h with h | h
    · left
      apply Subtype.ext
      change p.val = diam (frontierTime p).val
      exact Prod.ext (show p.val.1 = p.val.1 from rfl) h
    · right
      apply Subtype.ext
      change p.val = upper (frontierTime p).val
      exact Prod.ext (show p.val.1 = p.val.1 from rfl) h
  have hNZ (s : unitInterval) (p : Frontier) :
      (Submodule.Quotient.mk (originalFrontierSpliceHomotopy D v s p) :
        DiskNormalQuotient D.β (frontierBase p)) ≠ 0 := by
    obtain h | h := hCover p
    · exact h.symm ▸ hEdgeNZ false s (frontierTime p)
    · exact h.symm ▸ hEdgeNZ true s (frontierTime p)
  have hFixed (side : Bool) (s t : unitInterval) (ht : t.val ∈ smoothSpliceFixedRegion D.η) :
      originalFrontierSpliceHomotopy D v s (edge side t) = D.lift (edge side t) := by
    rw [hRead side s t,(hEdge side).2.2.1 s.val ht]
    exact (hOldLift side t).symm
  refine ⟨v,hVEdges,fun side => (hEdge side).1,(hEdge false).2.1,hNative,hQ,hNZ,?_,
    fun s t ht => ⟨hFixed false s t ht,hFixed true s t ht⟩⟩
  intro p
  constructor
  · change (1-(0 : ℝ)) • (D.lift p : VFour) + (0 : ℝ) • (v p : VFour) = D.lift p
    simp
  · change (1-(1 : ℝ)) • (D.lift p : VFour) + (1 : ℝ) • (v p : VFour) = v p
    simp

end Poincare4D.ActualNativeWhitneySmoothBoundarySplice
#print axioms Poincare4D.ActualNativeWhitneySmoothBoundarySplice.nativeWhitneySmoothBoundarySpliceTarget_holds
