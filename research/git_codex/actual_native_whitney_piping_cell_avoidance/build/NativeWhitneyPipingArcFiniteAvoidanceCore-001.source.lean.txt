import NativeWhitneyPipingCellAvoidanceLiteral
import NativeWhitneyPipingSourceArcCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyPipingCellAvoidance
open WholeWhitneyCollar (lens upper lensUpper)
open ManifoldRelativeImmersion (IPlane JFour)
open CollarFillingInsertion (lens_frontier_iff)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualImmersionSelfPairs (selfPairs)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (nativeWhitneyPipingSourceArcTarget_holds)

theorem nativeWhitneyPipingArcFiniteAvoidanceTarget_holds :
    nativeWhitneyPipingArcFiniteAvoidanceTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O d hits
    hSupport hOff hSmooth hRank hFrontClean hSelfFin hHitFin p y t₀ hPair hP₀ ht₀ B hB hpB hqB
  let q := planeCoordinates.symm (upper t₀)
  let cap := g '' closedBall (0 : ℂ) R
  obtain ⟨hp,hy,hpy⟩ := hPair
  have hTimeStrip : t₀ ∈ Ioo (D.η/2) (1-D.η/2) := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  have hTime : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hTimeStrip.1,D.etaPos],by linarith [hTimeStrip.2,D.etaPos]⟩
  let t : unitInterval := ⟨t₀,hTime.1.le,hTime.2.le⟩
  have hqCoord : planeCoordinates q = upper t₀ := planeCoordinates.apply_symm_apply _
  have hUpperFront : upper t₀ ∈ frontier lens :=
    (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  have hqFrontPlane : q ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates q ∈ frontier lens
    rwa [hqCoord]
  have hFrontEq : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hqFront : q ∈ frontier complexLens := hFrontEq ▸ hqFrontPlane
  have hqLens : q ∈ complexLens := by
    change planeCoordinates q ∈ lens
    rw [hqCoord]
    exact (lensUpper t).property
  have hqNotInt : q ∉ interior complexLens := hqFront.2
  have hqBeta : β q = g (D.Δ t₀) := by
    calc
      β q = d q := hOff (show q ∈ (closure O)ᶜ from fun h => hqNotInt (hSupport h))
      _ = D.β q := C.twist.whole_frontier_fixed 1 hqFrontPlane
      _ = g (D.Δ t₀) := (D.boundaryRead t₀ t.property).2
  have hUpperCap : g (D.Δ t₀) ∈ cap := by
    have hBand : (t₀,0) ∈ edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ :=
      ⟨ht₀,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
    have hQCap := (D.upperJet.target_and_sheet (t₀,0) hBand).2.mpr rfl
    have hQ : D.Q (t₀,0) = g (D.Δ t₀) := D.upperRegular.axis t₀ hTimeStrip
    exact hQ ▸ hQCap
  let selfFeet := Prod.fst '' selfPairs β complexLens
  let otherFeet := (Prod.fst '' hits) \ {p}
  let forbidden := (selfFeet ∪ otherFeet) ∪ B
  have hForbidden : forbidden.Finite :=
    ((hSelfFin.image Prod.fst).union ((hHitFin.image Prod.fst).subset sdiff_subset)).union hB
  have hNoSelfFoot (z : ℂ)
      (hUnique : ∀ w ∈ complexLens, β w = β z → w = z) : z ∉ selfFeet := by
    rintro ⟨⟨a,b⟩,hab,he⟩
    change a = z at he
    subst a
    exact hab.2.2.1 (hUnique b hab.2.1 hab.2.2.2.symm).symm
  have hPForbidden : p ∉ forbidden := by
    rintro ((h | h) | h)
    · exact hNoSelfFoot p hP₀ h
    · exact h.2 (mem_singleton p)
    · exact hpB h
  have hQForbidden : q ∉ forbidden := by
    rintro ((h | h) | h)
    · exact hNoSelfFoot q (fun w hw hEq => (hFrontClean q hqFront w hw hEq.symm).symm) h
    · obtain ⟨⟨a,b⟩,hab,he⟩ := h.1
      change a = q at he
      subst a
      exact hqNotInt hab.1
    · exact hqB h
  obtain ⟨γ,hγ₀,hγ₁,hγInj,hγSmooth,hγReg,hγInterior,hγAvoid,hSlopeEq,hSlopePos⟩ :=
    nativeWhitneyPipingSourceArcTarget_holds p t₀ hp hTime forbidden hForbidden hPForbidden hQForbidden
  have hγLens (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ s ∈ complexLens := by
    by_cases h : s = 1
    · rw [h,hγ₁]
      exact hqLens
    · exact interior_subset (hγInterior s ⟨hs.1,lt_of_le_of_ne hs.2 h⟩)
  have hFiber (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ w ∈ complexLens, β w = β (γ s) → w = γ s := by
    intro w hw he
    by_contra hne
    apply hγAvoid s hs
    exact Or.inl (Or.inl ⟨(γ s,w),⟨hγLens s hs,hw,Ne.symm hne,he.symm⟩,rfl⟩)
  have hγM : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ γ := hγSmooth.contMDiff
  have hPhys : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β ∘ γ) := hSmooth.comp hγM
  have hPhysReg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) s (1 : ℝ) ≠ 0 := by
    rw [mfderiv_comp s (hSmooth.mdifferentiableAt (by simp)) (hγM.mdifferentiableAt (by simp))]
    change mfderiv IPlane JFour β (γ s) (mfderiv 𝓘(ℝ,ℝ) IPlane γ s (1 : ℝ)) ≠ 0
    rw [mfderiv_eq_fderiv]
    change mfderiv IPlane JFour β (γ s) ((fderiv ℝ γ s) (1 : ℝ)) ≠ 0
    rw [fderiv_apply_one_eq_deriv]
    intro h
    exact hγReg s (hRank (γ s) (hγLens s hs) (h.trans (map_zero _).symm))
  have hEmbedding : IsClosedEmbedding (fun s : Icc (0 : ℝ) 1 => β (γ s.val)) := by
    let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    apply (hPhys.continuous.comp continuous_subtype_val).isClosedEmbedding
    intro s s' h
    exact Subtype.ext (hγInj (hFiber s'.val s'.property (γ s.val) (hγLens s.val s.property) h))
  have hStart : β (γ 0) = g y := (congrArg β hγ₀).trans hpy
  have hEnd : β (γ 1) = g (D.Δ t₀) := (congrArg β hγ₁).trans hqBeta
  have hStartCap : β (γ 0) ∈ cap := ⟨y,hy,hStart.symm⟩
  have hEndCap : β (γ 1) ∈ cap := hEnd.symm ▸ hUpperCap
  have hCapTrace (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      β (γ s) ∈ cap ↔ s = 0 ∨ s = 1 := by
    constructor
    · intro h
      by_cases hs₀ : s = 0
      · exact Or.inl hs₀
      by_cases hs₁ : s = 1
      · exact Or.inr hs₁
      obtain ⟨w,hw,hEq⟩ := h
      have hFoot : γ s ∈ Prod.fst '' hits :=
        ⟨(γ s,w),⟨hγInterior s ⟨hs.1,lt_of_le_of_ne hs.2 hs₁⟩,hw,hEq.symm⟩,rfl⟩
      have hnP : γ s ∉ ({p} : Set ℂ) := by
        intro he
        exact hs₀ (hγInj ((mem_singleton_iff.mp he).trans hγ₀.symm))
      exact False.elim (hγAvoid s hs (Or.inl (Or.inr ⟨hFoot,hnP⟩)))
    · rintro (rfl | rfl)
      · exact hStartCap
      · exact hEndCap
  refine ⟨γ,hγ₀,hγ₁,hγInj,hγSmooth,hγReg,hγInterior,hSlopeEq,hSlopePos,hPhys,hPhysReg,
    hEmbedding,hFiber,hStart,hEnd,hCapTrace,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,hCap⟩
      change β (γ s) ∈ {g y,g (D.Δ t₀)}
      rcases (hCapTrace s hs).mp hCap with rfl | rfl
      · rw [hStart]
        exact mem_insert _ _
      · rw [hEnd]
        exact mem_insert_of_mem _ (mem_singleton _)
    · intro hz
      rcases mem_insert_iff.mp hz with rfl | hz
      · exact ⟨⟨0,by norm_num,hStart⟩,hStart ▸ hStartCap⟩
      · obtain rfl := mem_singleton_iff.mp hz
        exact ⟨⟨1,by norm_num,hEnd⟩,hUpperCap⟩
  · intro s hs h
    exact hγAvoid s hs (Or.inr h)

end Poincare4D.ActualNativeWhitneyPipingCellAvoidance
#print axioms Poincare4D.ActualNativeWhitneyPipingCellAvoidance.nativeWhitneyPipingArcFiniteAvoidanceTarget_holds
