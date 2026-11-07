import OriginalQtCapFingerCurrentMatchedWindowTarget
import OriginalQtCapFingerCurrentMatchedWindowAmbientAux
import OriginalQtCapFingerCurrentMatchedWindowMatchAux
import NativePipingSelectedCapRoomsCore
import NativePipingLensHalfPlaneStripCore
import NativePipingCurrentCapExitCore
import NativeCapFingerSurvivorRoomCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativePipingSelectedCapRooms (nativePipingSelectedCapRoomsTarget_holds)
open ActualNativePipingLensHalfPlaneStrip (nativePipingLensHalfPlaneStripTarget_holds)
open ActualNativePipingCurrentCapExit (nativePipingCurrentCapExitTarget_holds)
open ActualNativeCapFingerSurvivorRoom (nativeCapFingerSurvivorRightTangentTarget_holds)

/-- Assemble the exact whole matched window on the already chosen surviving arc. -/
theorem current_matched_window_of_fresh_arc
    (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D)
    (βc f : ℂ → X) (Ocur Pmove : Set ℂ)
    (aCap : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (pNext yNext : ℂ) (t₀ : ℝ) (Favoid : Set ℂ) (γNext : ℝ → ℂ)
    (hSupport : closure Ocur ⊆ interior complexLens)
    (hOff : EqOn βc (lowerTwistActualDisk D.β C.Ψ C.δ C.m) (closure Ocur)ᶜ)
    (hβSmooth : ContMDiff IPlane JFour ∞ βc)
    (hβRank : ∀ z ∈ complexLens, Injective (mfderiv IPlane JFour βc z))
    (hβInterior : ∀ z ∈ complexLens, JFour.IsInteriorPoint (βc z))
    (hgContinuous : Continuous g)
    (hfSmooth : ContMDiff IPlane JFour ∞ f)
    (hfStartRank : Injective (mfderiv IPlane JFour f yNext))
    (hMoveCompact : IsCompact Pmove)
    (hMoveSource : Pmove ⊆ aCap.source)
    (haFront : Disjoint aCap.source (g ⁻¹' (βc '' frontier complexLens)))
    (hFixed : EqOn f g Pmoveᶜ)
    (hMixedCurrent : {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧
      q.2 ∈ closedBall (0 : ℂ) R ∧ βc q.1 = f q.2}.Finite)
    (hpNext : pNext ∈ interior complexLens)
    (hyNext : yNext ∈ ball (0 : ℂ) R)
    (hyExit : D.Δ t₀ ∈ ball (0 : ℂ) R)
    (hTime : t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η))
    (hArc : pipingArcAvoidanceRead D βc pNext yNext t₀ Favoid γNext)
    (hTrace : (βc ∘ γNext) '' Icc (0 : ℝ) 1 ⊆ (g '' Pmove ∪ f '' Pmove)ᶜ)
    (hStart : βc (γNext 0) = f yNext)
    (hExit : βc (γNext 1) = f (D.Δ t₀))
    (hCapIff : ∀ t ∈ Icc (0 : ℝ) 1,
      βc (γNext t) ∈ f '' closedBall (0 : ℂ) R ↔ t = 0 ∨ t = 1)
    (hStartFibre : closedBall (0 : ℂ) R ∩ f ⁻¹' {βc (γNext 0)} = {yNext})
    (hExitFibre : closedBall (0 : ℂ) R ∩ f ⁻¹' {βc (γNext 1)} = {D.Δ t₀})
    (hStartGerm : f =ᶠ[𝓝 yNext] g)
    (hCurrentCompl : ∀ h : f yNext = βc pNext,
      IsCompl (mfderiv IPlane JFour βc pNext).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f yNext)).range)) :
    let K := closedBall (0 : ℂ) R
    let W := (g '' Pmove ∪ f '' Pmove)ᶜ
    let Γ := βc ∘ γNext
    let Qw := g '' Pmove ∪ f '' Pmove
    let y₀ := yNext
    let y₁ := D.Δ t₀
    IsCompact Qw ∧ Disjoint Qw (Γ '' Icc (0 : ℝ) 1) ∧ y₀ ≠ y₁ ∧
    ∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (rArc : ℝ),
      nativeWholeArcTubeRead Γ Qw Tarc rArc ∧
      ∃ Aw : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞,
        let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
        (Aw : (ℂ × ℂ) → X) = Araw ∧ (Aw.symm : X → (ℂ × ℂ)) = Araw.symm ∧
        Aw.source = Araw.source ∩ Araw ⁻¹' W ∧ Aw.target = Araw.target ∩ W ∧ Aw.target ⊆ W ∧
        (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Aw.source ∧ Aw (axis t) = Γ t ∧
          Γ t ∈ Aw.target ∧ Aw.symm (Γ t) = axis t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Aw (axis s)) =ᶠ[𝓝 t] Γ) ∧
        ∃ (c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (V : Set ℂ)
          (dLens : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
          c ≠ 0 ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
          IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
          (∀ t : ℝ, σ (t : ℂ) = γNext t) ∧
          ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
            fun u => planeCoordinates.symm (upper (t₀ + c*u))) ∧
          (∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1) ∧
          dLens.source = Subtype.val ⁻¹' (σ '' V) ∧ dLens.target = Subtype.val ⁻¹' V ∧
          (∀ x ∈ dLens.source, (dLens x).val = σ.symm x.val ∧ σ (dLens x).val = x.val) ∧
          (∀ z ∈ dLens.target, (dLens.symm z).val = σ z.val ∧ σ.symm (dLens.symm z).val = z.val) ∧
          let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
          let βs := βc ∘ σ
          let f₀ := fun z : ℂ => f (y₀ + z)
          let f₁ := f ∘ ψ
          ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
            (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = y₁ ∧ Ψ.symm y₁ = 0 ∧
            Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Pmoveᶜ) ∧ EqOn Ψ ψ Ψ.source ∧
            EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source ∧ ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
            (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x) ∧ f₁ 0 = βs 1 ∧
            f₁ =ᶠ[𝓝 0] (g ∘ ψ) ∧ mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 ∧
            (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ)*Complex.I)) ∧
            mfderiv IPlane JFour f₁ 0 Complex.I ∉ (mfderiv IPlane JFour βs 1).toLinearMap.range ∧
            ∃ (L : ℂ ≃L[ℝ] ℂ) (M : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞) (δM : ℝ),
              0 < δM ∧ M.target ⊆ Aw.target ∧
              ((fun z : ℂ => M (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
              (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ M.source ∧ M (axis t) = Γ t ∧
                Γ t ∈ M.target ∧ M.symm (Γ t) = axis t) ∧
              cthickening δM (axis '' Icc (0 : ℝ) 1) ⊆ M.source ∧
              (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
                max |u| ‖w‖ ≤ δM → ((⟨t,u⟩ : ℂ),w) ∈ M.source) ∧
              (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ M.source ∧ M (startAxis w) = f₀ (L w)) ∧
              (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ M.source ∧ M (exitAxis z) = f₁ z) ∧
              ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
                (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
                Ewin.source ⊆ M.source ∧ Ewin.target ⊆ M.target ∧ Ewin.target ⊆ W ∧
                (Ewin : (ℂ × ℂ) → X) = M ∧ (Ewin.symm : X → (ℂ × ℂ)) = M.symm ∧
                (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y₀ ∧ b.symm 0 = y₁ ∧
                a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
                Disjoint a.source (f ⁻¹' (βc '' frontier complexLens)) ∧
                (∀ x ∈ a.source, a x = L.symm (x - y₀)) ∧
                (∀ z : ℂ, a.symm z = y₀ + L z) ∧
                (∀ x ∈ b.source, b x = Ψ.symm x) ∧ (∀ z : ℂ, b.symm z = Ψ z) ∧
                (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K, βc z = f x → z = pNext ∧ x = y₀) ∧
                (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = Γ t ∧
                  Γ t ∈ Ewin.target ∧ Ewin.symm (Γ t) = axis t) ∧
                K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
                (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
                (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
                ((fun z : ℂ => Ewin (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
                ∀ z ∈ complexLens, βc z ∈ Ewin.target →
                  z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
                    (v,0) ∈ Ewin.source ∧ βc z = Ewin (v,0) := by
  intro K W Γ Qw y₀ y₁
  have hQ : IsCompact Qw := (hMoveCompact.image hgContinuous).union (hMoveCompact.image hfSmooth.continuous)
  have hQDisj : Disjoint Qw (Γ '' Icc (0 : ℝ) 1) :=
    disjoint_left.mpr (fun _ hQw hΓ => hTrace hΓ hQw)
  have hArcFields := hArc
  obtain ⟨hγ₀,hγ₁,hγinj,hγsmooth,hγreg,hγint,_hγder,hγout,_hPhys,_hPhysReg,hEmb,hFibre,
    hStartOld,_hEndOld,_hCapOld,_hCapImageOld,_hAvoid⟩ := hArcFields
  have hDifferent : y₀ ≠ y₁ := by
    intro he
    let s₀ : Icc (0 : ℝ) 1 := ⟨0,by norm_num⟩
    let s₁ : Icc (0 : ℝ) 1 := ⟨1,by norm_num⟩
    have hs : s₀ = s₁ := hEmb.injective (hStart.trans ((congrArg f he).trans hExit.symm))
    exact zero_ne_one (congrArg Subtype.val hs)
  obtain ⟨Tarc,rArc,hTube,Aw,hAwF,hAwI,hAwS,hAwT,hAwW,hAwAxis,hAwGerm⟩ :=
    ambient_window_of_fresh_piping_arc X ι S g R E i j D βc pNext yNext t₀ Favoid γNext
      hArc hβInterior Qw hQ hQDisj
  refine ⟨hQ,hQDisj,hDifferent,Tarc,rArc,hTube,Aw,hAwF,hAwI,hAwS,hAwT,hAwW,hAwAxis,hAwGerm,?_⟩
  have hβp : βc pNext = f yNext := by simpa only [hγ₀] using hStart
  have hβUnique : ∀ z ∈ complexLens, βc z = βc pNext → z = pNext := by
    intro z hz he
    simpa only [hγ₀] using hFibre 0 ⟨le_rfl,zero_le_one⟩ z hz (by simpa only [hγ₀] using he)
  obtain ⟨U₀,U₁,hU₀,hU₁,hyU,hΔU,hU₀Ball,hU₁Ball,hUD,hFront,hIso⟩ :=
    nativePipingSelectedCapRoomsTarget_holds X R βc f pNext yNext y₁
      hβSmooth.continuous hfSmooth.continuous hpNext hyNext hyExit hDifferent hβp hMixedCurrent hβUnique
  have ht : t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := hTime
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  obtain ⟨c,σ,V,dLens,hc,hσsmooth,hV,hVσ,hAxisV,hσγ,hσedge,hSide,hDSource,hDTarget,
    hDForward,hDInverse,_hDAxis⟩ :=
    nativePipingLensHalfPlaneStripTarget_holds γNext t₀ ht hγ₁ hγinj.injOn hγsmooth
      (fun t _ => hγreg t) hγint hγout
  refine ⟨c,σ,V,dLens,hc,hσsmooth,hV,hVσ,hAxisV,hσγ,hσedge,hSide,hDSource,hDTarget,hDForward,hDInverse,?_⟩
  have hOldCompl := nativeCapFingerSurvivorRightTangentTarget_holds
    X βc f g pNext yNext hStartGerm.symm hCurrentCompl
  have hOldAtStart : ∀ z : ℂ, z = pNext → ∀ h : g yNext = βc z,
      IsCompl (mfderiv IPlane JFour βc z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g yNext)).range) := by
    intro z hz h
    subst z
    exact hOldCompl h
  obtain ⟨_hExitEq,_hExitNormal,_hExitNonzero,_hExitNot,Ψ,hΨ₀,hΨy,hΨinv,hΨT,hΨeq,hΨCapEq,
    hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans⟩ :=
    nativePipingCurrentCapExitTarget_holds X ι S g R E i j D C βc f Ocur Pmove aCap
      hSupport hOff hβSmooth hMoveCompact hMoveSource haFront hFixed γNext yNext t₀ hStartOld.symm
      hTime hγ₁ hγsmooth (hγreg 0) hγout (by rw [hγ₀]; exact hβRank pNext (interior_subset hpNext))
      (hOldAtStart (γNext 0) hγ₀ hStartOld.symm) c σ hc hσsmooth hσγ hσedge U₁ hU₁ hΔU
  have hΨTarget : Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Pmoveᶜ) :=
    fun _ hz => ⟨(hΨT hz).1,hU₁Ball (hΨT hz).2.1,(hΨT hz).2.2⟩
  refine ⟨Ψ,hΨ₀,hΨy,hΨinv,hΨTarget,hΨeq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans,?_⟩
  let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
  exact matched_window_of_current_endpoint_reads X βc f γNext R pNext yNext y₁ W Aw σ V dLens
    Ψ (f ∘ ψ) U₀ U₁ hβSmooth hfSmooth hβRank hfStartRank hγ₀ hStart hCurrentCompl hAwW
    (fun t ht' => ⟨(hAwAxis t ht').1,(hAwAxis t ht').2.1⟩)
    hσsmooth hV hVσ hAxisV hσγ hSide hDSource hDTarget hDForward hFibre hΨ₀ hΨy
    hf₁Smooth hf₁Read hf₁Edge hf₁Trans hU₀ hU₁ hyU hΔU hU₀Ball hU₁Ball hUD hFront hIso
    hStartFibre hExitFibre hCapIff

end Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow

#print axioms Poincare4D.ActualOriginalQtCapFingerCurrentMatchedWindow.current_matched_window_of_fresh_arc
