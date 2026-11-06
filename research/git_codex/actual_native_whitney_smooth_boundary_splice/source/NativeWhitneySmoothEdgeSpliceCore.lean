import NativeWhitneySmoothBoundarySpliceTarget
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology Filter
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySmoothBoundarySplice
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgePasteStart signedEdgePasteFinish signedEdgePasteWeight signedEdgeConvex signedEdgePaste)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalPureLeftEnd)

private theorem smoothNativeBlend {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (side : Bool) (v w : ℝ → VFour) (r : ℝ → ℝ) (t : ℝ)
    (hv : ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β side v) t)
    (hw : ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β side w) t)
    (hr : ContDiffAt ℝ ∞ r t) :
    ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
      (signedSpliceNative β side (fun x => signedEdgeConvex (r x) (v x) (w x))) t := by
  let p := fun x => β (signedSpliceSource side x)
  let e := trivializationAt VFour (TangentSpace JFour : X → Type) (p t)
  have hv' := Bundle.contMDiffAt_totalSpace.mp hv
  have hw' := Bundle.contMDiffAt_totalSpace.mp hw
  have hBase : ContMDiffAt 𝓘(ℝ,ℝ) JFour ∞ p t := hv'.1
  have hEvent : ∀ᶠ x in 𝓝 t, p x ∈ e.baseSet :=
    hBase.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  have hV : ContDiffAt ℝ ∞ (fun x => (e (signedSpliceNative β side v x)).2) t :=
    contMDiffAt_iff_contDiffAt.mp hv'.2
  have hW : ContDiffAt ℝ ∞ (fun x => (e (signedSpliceNative β side w x)).2) t :=
    contMDiffAt_iff_contDiffAt.mp hw'.2
  have hR : ContDiffAt ℝ ∞ (fun x => (1 : ℝ) - r x) t :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1 : ℝ)) t).sub hr
  have hLin : ContDiffAt ℝ ∞ (fun x =>
      (1-r x) • (e (signedSpliceNative β side v x)).2 +
        r x • (e (signedSpliceNative β side w x)).2) t :=
    (hR.smul hV).add (hr.smul hW)
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hBase,contMDiffAt_iff_contDiffAt.mpr ?_⟩
  apply hLin.congr_of_eventuallyEq
  filter_upwards [hEvent] with x hx
  change (e (⟨p x,(1-r x) • v x + r x • w x⟩ : TangentBundle JFour X)).2 =
    (1-r x) • (e (⟨p x,v x⟩ : TangentBundle JFour X)).2 +
      r x • (e (⟨p x,w x⟩ : TangentBundle JFour X)).2
  exact ((e.linear ℝ hx).map_add _ _).trans
    (congrArg₂ (· + ·) ((e.linear ℝ hx).map_smul (1-r x) (v x))
      ((e.linear ℝ hx).map_smul (r x) (w x)))

private theorem convex_reweight (s a b : ℝ) (v w : VFour) :
    signedEdgeConvex s (signedEdgeConvex a v w) (signedEdgeConvex b v w) =
      signedEdgeConvex ((1-s)*a+s*b) v w := by
  unfold signedEdgeConvex
  module

private theorem convex_self (s : ℝ) (v : VFour) : signedEdgeConvex s v v = v := by
  rw [signedEdgeConvex,← add_smul,sub_add_cancel,one_smul]

theorem nativeWhitneySmoothEdgeSpliceTarget_holds : nativeWhitneySmoothEdgeSpliceTarget := by
  intro X _ _ _ _ β side η c₀ m c₁ hη hηmax hOld hBlend hGerms
  let a := signedEdgePasteStart η
  let b := signedEdgePasteFinish η
  let old := signedEdgePaste η c₀ m c₁
  let new := smoothSignedEdgePaste η c₀ m c₁
  let W := signedEdgePasteWeight a b
  let L := smoothSignedEdgeWeight a b
  let R : ℝ → ℝ := fun t => L (1-t)
  have ha : 0 ≤ a := by dsimp [a,signedEdgePasteStart,originalJetLower,originalPureLeftEnd]; linarith
  have hab : a < b := by
    dsimp [a,b,signedEdgePasteStart,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd]
    linarith
  have hb : b ≤ 47/96 := by
    dsimp [b,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd]
    linarith
  have hbc : b < 1-b := by linarith
  have hba : 0 < b-a := sub_pos.mpr hab
  have hWMem (t : ℝ) (ht : t ∈ Icc a b) : W t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le,(div_le_iff₀ hba).mpr (by linarith [ht.2])⟩
  have hW0 : W a = 0 := by simp [W,signedEdgePasteWeight]
  have hW1 : W b = 1 := by simp [W,signedEdgePasteWeight,hba.ne']
  have hL0 (t : ℝ) (ht : t ≤ a) : L t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hba.le)
  have hL1 (t : ℝ) (ht : b ≤ t) : L t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hba).mpr (by linarith))
  have hLMem (t : ℝ) : L t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hLS : ContDiff ℝ ∞ L :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b-a))
  have hRS : ContDiff ℝ ∞ R := hLS.comp (contDiff_const.sub contDiff_id)
  have hOldFormula (t : ℝ) :
      old t = if t ≤ a then c₀ t else if t ≤ b then signedEdgeConvex (W t) (c₀ t) (m t)
        else if t ≤ 1-b then m t else if t ≤ 1-a then signedEdgeConvex (W (1-t)) (c₁ t) (m t)
        else c₁ t := rfl
  have hOldLeft (t : ℝ) (ht : t ≤ a) : old t = c₀ t := by rw [hOldFormula,ite_eq_left ht]
  have hOldMid (t : ℝ) (ht : t ∈ Icc b (1-b)) : old t = m t := by
    rw [hOldFormula,ite_eq_right (not_le.mpr (hab.trans_le ht.1))]
    by_cases he : t ≤ b
    · have heq := le_antisymm he ht.1
      subst t
      simp [hW1,signedEdgeConvex]
    · rw [ite_eq_right he,ite_eq_left ht.2]
  have hOldRight (t : ℝ) (ht : 1-a ≤ t) : old t = c₁ t := by
    have h1 : 1-b < t := by linarith
    have h2 : b < t := hbc.trans h1
    rw [hOldFormula,ite_eq_right (not_le.mpr (hab.trans h2)),ite_eq_right (not_le.mpr h2),
      ite_eq_right (not_le.mpr h1)]
    by_cases he : t ≤ 1-a
    · have heq := le_antisymm he ht
      subst t
      rw [ite_eq_left le_rfl,show 1-(1-a)=a by ring,hW0]
      simp [signedEdgeConvex]
    · rw [ite_eq_right he]
  have hOldMixL (t : ℝ) (ht : t ∈ Icc a b) :
      old t = signedEdgeConvex (W t) (c₀ t) (m t) := by
    by_cases he : t ≤ a
    · have heq := le_antisymm he ht.1
      subst t
      rw [hOldLeft a le_rfl,hW0]
      simp [signedEdgeConvex]
    · rw [hOldFormula,ite_eq_right he,ite_eq_left ht.2]
  have hOldMixR (t : ℝ) (ht : t ∈ Icc (1-b) (1-a)) :
      old t = signedEdgeConvex (W (1-t)) (c₁ t) (m t) := by
    by_cases he : t ≤ 1-b
    · have heq := le_antisymm he ht.1
      subst t
      rw [hOldMid (1-b) ⟨hbc.le,le_rfl⟩,show 1-(1-b)=b by ring,hW1]
      simp [signedEdgeConvex]
    · have hbt := hbc.trans_le ht.1
      rw [hOldFormula,ite_eq_right (not_le.mpr (hab.trans hbt)),ite_eq_right (not_le.mpr hbt),
        ite_eq_right he,ite_eq_left ht.2]
  have hNewMixL (t : ℝ) (ht : t ≤ 1-b) :
      new t = signedEdgeConvex (L t) (c₀ t) (m t) := by
    change signedEdgeConvex (L (1-t)) (c₁ t) (signedEdgeConvex (L t) (c₀ t) (m t)) = _
    rw [hL1 (1-t) (by linarith)]
    simp [signedEdgeConvex]
  have hNewMixR (t : ℝ) (ht : b ≤ t) :
      new t = signedEdgeConvex (R t) (c₁ t) (m t) := by
    change signedEdgeConvex (R t) (c₁ t) (signedEdgeConvex (L t) (c₀ t) (m t)) = _
    rw [hL1 t ht]
    simp [signedEdgeConvex]
  have hNewLeft (t : ℝ) (ht : t ≤ a) : new t = c₀ t := by
    rw [hNewMixL t (ht.trans (hab.trans hbc).le),hL0 t ht]
    simp [signedEdgeConvex]
  have hNewMid (t : ℝ) (ht : t ∈ Icc b (1-b)) : new t = m t := by
    rw [hNewMixL t ht.2,hL1 t ht.1]
    simp [signedEdgeConvex]
  have hNewRight (t : ℝ) (ht : 1-a ≤ t) : new t = c₁ t := by
    rw [hNewMixR t (by linarith : b ≤ t)]
    change signedEdgeConvex (L (1-t)) (c₁ t) (m t) = c₁ t
    rw [hL0 (1-t) (by linarith)]
    simp [signedEdgeConvex]
  rcases hGerms with ⟨hC₀,hM,hC₁⟩
  have hSmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞ (signedSpliceNative β side new) t := by
    let lift (x : ℝ) (v : VFour) : TangentBundle JFour X :=
      ⟨β (signedSpliceSource side x),v⟩
    by_cases hLeft : t < a
    · apply (hC₀ t ⟨ht.1,(hLeft.trans hab).le⟩).congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds hLeft] with x hx
      exact congrArg (lift x) (hNewLeft x (le_of_lt hx))
    by_cases hMidL : t ≤ b
    · have hTa : a ≤ t := le_of_not_gt hLeft
      have hTR : t ≤ 1-a := by linarith
      have hs := smoothNativeBlend β side c₀ m L t
        (hC₀ t ⟨ht.1,hMidL⟩) (hM t ⟨hTa,hTR⟩) hLS.contDiffAt
      apply hs.congr_of_eventuallyEq
      filter_upwards [isOpen_Iio.mem_nhds (hMidL.trans_lt hbc)] with x hx
      exact congrArg (lift x) (hNewMixL x (le_of_lt hx))
    by_cases hMidR : t < 1-b
    · have hTB : b < t := lt_of_not_ge hMidL
      have hs := hM t ⟨(hab.trans hTB).le,by linarith⟩
      apply hs.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hTB,hMidR⟩] with x hx
      exact congrArg (lift x) (hNewMid x ⟨hx.1.le,hx.2.le⟩)
    by_cases hRight : t ≤ 1-a
    · have hTB : b < t := lt_of_not_ge hMidL
      have hs := smoothNativeBlend β side c₁ m R t
        (hC₁ t ⟨le_of_not_gt hMidR,ht.2⟩) (hM t ⟨(hab.trans hTB).le,hRight⟩) hRS.contDiffAt
      apply hs.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds hTB] with x hx
      exact congrArg (lift x) (hNewMixR x (le_of_lt hx))
    · have hTR : 1-a < t := lt_of_not_ge hRight
      apply (hC₁ t ⟨by linarith,ht.2⟩).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds hTR] with x hx
      exact congrArg (lift x) (hNewRight x (le_of_lt hx))
  have hCentral : Icc (47/96 : ℝ) (49/96) ⊆ smoothSpliceFixedRegion η := by
    intro t ht
    exact Or.inl (Or.inr (show t ∈ Icc b (1-b) from ⟨hb.trans ht.1,by linarith [ht.2]⟩))
  have hFixed (s : ℝ) : EqOn (signedSpliceHomotopy η c₀ m c₁ s) old
      (smoothSpliceFixedRegion η) := by
    intro t ht
    have hSame : new t = old t := by
      rcases ht with ((h | h) | h)
      · exact (hNewLeft t h.2).trans (hOldLeft t h.2).symm
      · exact (hNewMid t h).trans (hOldMid t h).symm
      · exact (hNewRight t h.1).trans (hOldRight t h.1).symm
    change signedEdgeConvex s (old t) (new t) = old t
    rw [hSame,convex_self]
  have hBetween (s x y : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      (1-s)*x+s*y ∈ Icc (0 : ℝ) 1 := by
    have hs' := sub_nonneg.mpr hs.2
    refine ⟨add_nonneg (mul_nonneg hs' hx.1) (mul_nonneg hs.1 hy.1),?_⟩
    calc
      (1-s)*x+s*y ≤ (1-s)*1+s*1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 hs') (mul_le_mul_of_nonneg_left hy.2 hs.1)
      _ = 1 := by ring
  refine ⟨hSmooth,hCentral,hFixed,fun t => ⟨?_,?_⟩,?_⟩
  · simp [signedSpliceHomotopy,signedEdgeConvex]
  · simp [signedSpliceHomotopy,signedEdgeConvex]
  · intro s hs t ht
    by_cases hTa : t ≤ a
    · have hf : t ∈ smoothSpliceFixedRegion η := Or.inl (Or.inl (show t ∈ Icc 0 a from ⟨ht.1,hTa⟩))
      rw [hFixed s hf]
      exact hOld t ht
    by_cases hTb : t ≤ b
    · have htL : t ∈ Icc a b := ⟨le_of_not_ge hTa,hTb⟩
      change signedSpliceQuotientNonzero β side t (signedEdgeConvex s (old t) (new t))
      rw [hOldMixL t htL,hNewMixL t (hTb.trans hbc.le),convex_reweight]
      exact hBlend.1 t htL _ (hBetween s (W t) (L t) hs (hWMem t htL) (hLMem t))
    by_cases hTc : t ≤ 1-b
    · have hf : t ∈ smoothSpliceFixedRegion η :=
        Or.inl (Or.inr (show t ∈ Icc b (1-b) from ⟨le_of_not_ge hTb,hTc⟩))
      rw [hFixed s hf]
      exact hOld t ht
    by_cases hTd : t ≤ 1-a
    · have htR : t ∈ Icc (1-b) (1-a) := ⟨le_of_not_ge hTc,hTd⟩
      have hRev : 1-t ∈ Icc a b := ⟨by linarith [htR.2],by linarith [htR.1]⟩
      change signedSpliceQuotientNonzero β side t (signedEdgeConvex s (old t) (new t))
      rw [hOldMixR t htR,hNewMixR t (le_of_not_ge hTb),convex_reweight]
      exact hBlend.2 t htR _ (hBetween s (W (1-t)) (L (1-t)) hs (hWMem (1-t) hRev) (hLMem (1-t)))
    · have hf : t ∈ smoothSpliceFixedRegion η :=
        Or.inr (show t ∈ Icc (1-a) 1 from ⟨le_of_not_ge hTd,ht.2⟩)
      rw [hFixed s hf]
      exact hOld t ht

end Poincare4D.ActualNativeWhitneySmoothBoundarySplice
#print axioms Poincare4D.ActualNativeWhitneySmoothBoundarySplice.nativeWhitneySmoothEdgeSpliceTarget_holds
