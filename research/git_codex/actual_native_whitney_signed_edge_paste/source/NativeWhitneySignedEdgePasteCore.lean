import NativeWhitneySignedEdgePasteLiteral
import Mathlib.Topology.VectorBundle.Basic

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology Filter Bundle
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySignedEdgePaste
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollarJets
  (originalJetLower originalJetUpper originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm originalPureEndpointBranch)

private theorem continuousOn_native_linear
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (p : ℝ → X) (v w : ∀ t, TangentSpace JFour (p t)) (r s : ℝ → ℝ) {J : Set ℝ}
    (hv : ContinuousOn (fun t => (⟨p t,v t⟩ : TangentBundle JFour X)) J)
    (hw : ContinuousOn (fun t => (⟨p t,w t⟩ : TangentBundle JFour X)) J)
    (hr : ContinuousOn r J) (hs : ContinuousOn s J) :
    ContinuousOn (fun t => (⟨p t,r t • v t + s t • w t⟩ : TangentBundle JFour X)) J := by
  intro t ht
  let e := trivializationAt VFour (TangentSpace JFour : X → Type) (p t)
  have hV := (FiberBundle.continuousWithinAt_totalSpace VFour
    (fun x => (⟨p x,v x⟩ : TangentBundle JFour X))).mp (hv t ht)
  have hW := (FiberBundle.continuousWithinAt_totalSpace VFour
    (fun x => (⟨p x,w x⟩ : TangentBundle JFour X))).mp (hw t ht)
  have hBase : ContinuousWithinAt p J t := hV.1
  have hBaseAt : p t ∈ e.baseSet :=
    mem_baseSet_trivializationAt VFour (TangentSpace JFour : X → Type) (p t)
  have hEventually : ∀ᶠ x in 𝓝[J] t, p x ∈ e.baseSet :=
    hBase (e.open_baseSet.mem_nhds hBaseAt)
  have hCoord (x : ℝ) (hx : p x ∈ e.baseSet) :
      (e (⟨p x,r x • v x + s x • w x⟩ : TangentBundle JFour X)).2 =
        r x • (e (⟨p x,v x⟩ : TangentBundle JFour X)).2 +
          s x • (e (⟨p x,w x⟩ : TangentBundle JFour X)).2 := by
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx (r x • v x + s x • w x),
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx (v x),
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx (w x)]
    simp only [map_add,map_smul]
  apply (FiberBundle.continuousWithinAt_totalSpace VFour
    (fun x => (⟨p x,r x • v x + s x • w x⟩ : TangentBundle JFour X))).mpr
  refine ⟨hBase,?_⟩
  have hLinear : ContinuousWithinAt
      (fun x => r x • (e (⟨p x,v x⟩ : TangentBundle JFour X)).2 +
        s x • (e (⟨p x,w x⟩ : TangentBundle JFour X)).2) J t :=
    ((hr t ht).smul hV.2).add ((hs t ht).smul hW.2)
  exact hLinear.congr_of_eventuallyEq (hEventually.mono hCoord) (hCoord t hBaseAt)

private theorem continuousOn_native_scale
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (p : ℝ → X) (v : ∀ t, TangentSpace JFour (p t)) (σ : ℝ) {J : Set ℝ}
    (hv : ContinuousOn (fun t => (⟨p t,v t⟩ : TangentBundle JFour X)) J) :
    ContinuousOn (fun t => (⟨p t,σ • v t⟩ : TangentBundle JFour X)) J := by
  simpa only [zero_smul,add_zero] using
    continuousOn_native_linear p v v (fun _ => σ) (fun _ => 0)
      hv hv continuousOn_const continuousOn_const

private theorem continuousOn_native_convex
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    (p : ℝ → X) (v w : ∀ t, TangentSpace JFour (p t)) (r : ℝ → ℝ) {J : Set ℝ}
    (hv : ContinuousOn (fun t => (⟨p t,v t⟩ : TangentBundle JFour X)) J)
    (hw : ContinuousOn (fun t => (⟨p t,w t⟩ : TangentBundle JFour X)) J)
    (hr : ContinuousOn r J) :
    ContinuousOn (fun t => (⟨p t,signedEdgeConvex (r t) (v t) (w t)⟩ : TangentBundle JFour X)) J :=
  continuousOn_native_linear p v w (fun t => 1-r t) r hv hw (continuousOn_const.sub hr) hr

private theorem paste_weight_mem {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    signedEdgePasteWeight a b t ∈ Icc (0 : ℝ) 1 := by
  have hba : 0 < b-a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le,
    (div_le_iff₀ hba).mpr (by linarith [ht.2])⟩

private theorem quotient_smul_nonzero {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : Submodule ℝ V) (σ : ℝ) (v : V) (hσ : σ ≠ 0) (hv : B.mkQ v ≠ 0) :
    B.mkQ (σ • v) ≠ 0 := by
  rw [map_smul]
  exact smul_ne_zero hσ hv

theorem nativeWhitneySignedEdgePasteTarget_holds : nativeWhitneySignedEdgePasteTarget := by
  unfold nativeWhitneySignedEdgePasteTarget
  intro X _ _ _ _ S g R Γ Δ G₀ G₁ β side η σ₀ σm σ₁ m hη hηmax hσ₀ hσm hσ₁
    hCorner₀ hCorner₁ F B M c₀ c₁ w hm hmn hBlend₀ hBlend₁ a b v
  let p : ℝ → X := fun t => β (F t)
  have hL : 0 < originalJetLower η := by unfold originalJetLower; linarith
  have hLa : originalJetLower η < a := by
    simp only [a,signedEdgePasteStart,originalJetLower,originalPureLeftEnd]
    linarith
  have hAB : a < b := by
    simp only [a,b,signedEdgePasteStart,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd]
    linarith
  have hBP : b < originalPureLeftEnd η := by
    simp only [b,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd]
    linarith
  have hBC : b < 1-b := by
    simp only [b,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd]
    linarith
  have hRB : originalPureRightStart η < 1-b := by
    simp only [b,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd,originalPureRightStart]
    linarith
  have hRA : 1-a < originalJetUpper η := by
    simp only [a,signedEdgePasteStart,originalJetLower,originalPureLeftEnd,originalJetUpper]
    linarith
  have ha : 0 ≤ a := (hL.trans hLa).le
  have hb : 0 ≤ b := ha.trans hAB.le
  have hRight : 1-b ≤ 1-a := by linarith
  have hRightOne : 1-a ≤ 1 := by linarith
  have hCutWeight0 : signedEdgePasteWeight a b a = 0 := by simp [signedEdgePasteWeight]
  have hCutWeight1 : signedEdgePasteWeight a b b = 1 := by
    simp [signedEdgePasteWeight,sub_ne_zero.mpr hAB.ne']
  have hCutRWeight0 : signedEdgePasteWeight a b (1-(1-a)) = 0 := by
    rw [show 1-(1-a)=a by ring, hCutWeight0]
  have hCutRWeight1 : signedEdgePasteWeight a b (1-(1-b)) = 1 := by
    rw [show 1-(1-b)=b by ring, hCutWeight1]
  let f₀ : ℝ → VFour := fun t => signedEdgeConvex (signedEdgePasteWeight a b t) (c₀ t) (w t)
  let f₁ : ℝ → VFour :=
    fun t => signedEdgeConvex (signedEdgePasteWeight a b (1-t)) (c₁ t) (w t)
  have hFormula (t : ℝ) :
      v t = if t ≤ a then c₀ t else if t ≤ b then f₀ t
        else if t ≤ 1-b then w t else if t ≤ 1-a then f₁ t else c₁ t := rfl
  have hEq₀ : EqOn v c₀ (Icc 0 a) := by
    intro t ht
    rw [hFormula,ite_eq_left ht.2]
  have hEqL : EqOn v f₀ (Icc a b) := by
    intro t ht
    rw [hFormula]
    by_cases h : t ≤ a
    · have hta := le_antisymm h ht.1
      subst t
      simp only [ite_eq_left le_rfl,f₀,hCutWeight0,signedEdgeConvex,sub_zero,one_smul,zero_smul,add_zero]
    · rw [ite_eq_right h,ite_eq_left ht.2]
  have hEqM : EqOn v w (Icc b (1-b)) := by
    intro t ht
    rw [hFormula,ite_eq_right (not_le.mpr (hAB.trans_le ht.1))]
    by_cases h : t ≤ b
    · have htb := le_antisymm h ht.1
      subst t
      simp only [ite_eq_left le_rfl,f₀,hCutWeight1,signedEdgeConvex,sub_self,zero_smul,one_smul,zero_add]
    · rw [ite_eq_right h,ite_eq_left ht.2]
  have hEqR : EqOn v f₁ (Icc (1-b) (1-a)) := by
    intro t ht
    have hbt := hBC.trans_le ht.1
    rw [hFormula,ite_eq_right (not_le.mpr (hAB.trans hbt)),ite_eq_right (not_le.mpr hbt)]
    by_cases h : t ≤ 1-b
    · have htb := le_antisymm h ht.1
      subst t
      simp only [ite_eq_left le_rfl,f₁,hCutRWeight1,signedEdgeConvex,sub_self,zero_smul,one_smul,zero_add]
    · rw [ite_eq_right h,ite_eq_left ht.2]
  have hEq₁ : EqOn v c₁ (Icc (1-a) 1) := by
    intro t ht
    have hcb : 1-b < 1-a := by linarith
    have hct := hcb.trans_le ht.1
    have hbt := hBC.trans hct
    rw [hFormula,ite_eq_right (not_le.mpr (hAB.trans hbt)),ite_eq_right (not_le.mpr hbt),
      ite_eq_right (not_le.mpr hct)]
    by_cases h : t ≤ 1-a
    · have hta := le_antisymm h ht.1
      subst t
      simp only [ite_eq_left le_rfl,f₁,hCutRWeight0,signedEdgeConvex,sub_zero,one_smul,zero_smul,add_zero]
    · rw [ite_eq_right h]
  have hLeftJ : Icc (0 : ℝ) b ⊆ originalPureEndpointBranch false η := by
    intro t ht
    change t ∈ Icc (0 : ℝ) 1 ∧ t < originalPureLeftEnd η
    exact ⟨⟨ht.1,by linarith [ht.2]⟩,ht.2.trans_lt hBP⟩
  have hRightJ : Icc (1-b) (1 : ℝ) ⊆ originalPureEndpointBranch true η := by
    intro t ht
    change t ∈ Icc (0 : ℝ) 1 ∧ originalPureRightStart η < t
    exact ⟨⟨by linarith [ht.1],ht.2⟩,hRB.trans_le ht.1⟩
  have hCentralJ : Icc a (1-a) ⊆ M := by
    intro t ht
    exact ⟨hLa.trans_le ht.1,ht.2.trans_lt hRA⟩
  have hLeftC : ContinuousOn (fun t => (⟨p t,c₀ t⟩ : TangentBundle JFour X)) (Icc 0 b) :=
    continuousOn_native_scale p (signedEdgeCorner G₀ side) σ₀ (hCorner₀.1.mono hLeftJ)
  have hRightC : ContinuousOn (fun t => (⟨p t,c₁ t⟩ : TangentBundle JFour X)) (Icc (1-b) 1) :=
    continuousOn_native_scale p (signedEdgeCorner G₁ side) σ₁ (hCorner₁.1.mono hRightJ)
  have hMiddleC : ContinuousOn (fun t => (⟨p t,w t⟩ : TangentBundle JFour X)) (Icc a (1-a)) :=
    continuousOn_native_scale p m σm (hm.mono hCentralJ)
  have hWeight : Continuous (signedEdgePasteWeight a b) :=
    (continuous_id.sub continuous_const).div_const _
  have hWeightR : Continuous (fun t => signedEdgePasteWeight a b (1-t)) :=
    hWeight.comp (continuous_const.sub continuous_id)
  have h00 : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc le_rfl hAB.le
  have h0L : Icc a b ⊆ Icc 0 b := Icc_subset_Icc ha le_rfl
  have hML : Icc a b ⊆ Icc a (1-a) :=
    Icc_subset_Icc le_rfl (hBC.le.trans hRight)
  have hMM : Icc b (1-b) ⊆ Icc a (1-a) := Icc_subset_Icc hAB.le hRight
  have hMR : Icc (1-b) (1-a) ⊆ Icc a (1-a) :=
    Icc_subset_Icc (hAB.le.trans hBC.le) le_rfl
  have h1R : Icc (1-b) (1-a) ⊆ Icc (1-b) 1 := Icc_subset_Icc le_rfl hRightOne
  have h11 : Icc (1-a) (1 : ℝ) ⊆ Icc (1-b) 1 := Icc_subset_Icc hRight le_rfl
  have hCL := continuousOn_native_convex p c₀ w _ (hLeftC.mono h0L) (hMiddleC.mono hML) hWeight.continuousOn
  have hCR := continuousOn_native_convex p c₁ w _ (hRightC.mono h1R) (hMiddleC.mono hMR) hWeightR.continuousOn
  let V := fun t => (⟨p t,v t⟩ : TangentBundle JFour X)
  have hC₀ : ContinuousOn V (Icc 0 a) :=
    (hLeftC.mono h00).congr fun t ht => congrArg (fun x : VFour => (⟨p t,x⟩ : TangentBundle JFour X)) (hEq₀ ht)
  have hCL' : ContinuousOn V (Icc a b) :=
    hCL.congr fun t ht => congrArg (fun x : VFour => (⟨p t,x⟩ : TangentBundle JFour X)) (hEqL ht)
  have hCM : ContinuousOn V (Icc b (1-b)) :=
    (hMiddleC.mono hMM).congr fun t ht => congrArg (fun x : VFour => (⟨p t,x⟩ : TangentBundle JFour X)) (hEqM ht)
  have hCR' : ContinuousOn V (Icc (1-b) (1-a)) :=
    hCR.congr fun t ht => congrArg (fun x : VFour => (⟨p t,x⟩ : TangentBundle JFour X)) (hEqR ht)
  have hC₁ : ContinuousOn V (Icc (1-a) 1) :=
    (hRightC.mono h11).congr fun t ht => congrArg (fun x : VFour => (⟨p t,x⟩ : TangentBundle JFour X)) (hEq₁ ht)
  have hCover : ((((Icc 0 a ∪ Icc a b) ∪ Icc b (1-b)) ∪ Icc (1-b) (1-a)) ∪
      Icc (1-a) 1) = Icc 0 1 := by
    rw [Icc_union_Icc_eq_Icc ha hAB.le,Icc_union_Icc_eq_Icc hb hBC.le,
      Icc_union_Icc_eq_Icc (by linarith : 0 ≤ 1-b) hRight,
      Icc_union_Icc_eq_Icc (by linarith : 0 ≤ 1-a) hRightOne]
  have hClosed : ContinuousOn V (Icc 0 1) := by
    rw [← hCover]
    exact (((hC₀.union_of_isClosed hCL' isClosed_Icc isClosed_Icc).union_of_isClosed hCM
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed hCR'
      ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc).union_of_isClosed hC₁
      (((isClosed_Icc.union isClosed_Icc).union isClosed_Icc).union isClosed_Icc) isClosed_Icc
  refine ⟨hClosed,?_,?_,hEq₀,hEqL,hEqM,hEqR,hEq₁,?_⟩
  · rw [hEq₀ (show (0 : ℝ) ∈ Icc 0 a from ⟨le_rfl,ha⟩)]
    change σ₀ • signedEdgeCorner G₀ side 0 = _
    cases side <;> rfl
  · rw [hEq₁ (show (1 : ℝ) ∈ Icc (1-a) 1 from ⟨hRightOne,le_rfl⟩)]
    change σ₁ • signedEdgeCorner G₁ side 1 = _
    have hEnd : seamTime true (1 : ℝ) = 0 := sub_self (1 : ℝ)
    unfold signedEdgeCorner
    rw [hEnd]
    cases side <;> rfl
  · intro t ht
    have htCover : t ∈ ((((Icc 0 a ∪ Icc a b) ∪ Icc b (1-b)) ∪
        Icc (1-b) (1-a)) ∪ Icc (1-a) 1) := by rwa [hCover]
    rcases htCover with ((((ht₀ | htL) | htM) | htR) | ht₁)
    · rw [hEq₀ ht₀]
      change (B t).mkQ (σ₀ • signedEdgeCorner G₀ side t) ≠ 0
      rcases hCorner₀.2 t (hLeftJ (h00 ht₀)) with
        ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn⟩
      exact quotient_smul_nonzero (B t) σ₀ _ hσ₀ hn
    · rw [hEqL htL]
      have htO : t ∈ originalPureCornerOverlap false η :=
        ⟨hLa.trans_le htL.1,htL.2.trans_lt hBP⟩
      exact hBlend₀ t htO _ (paste_weight_mem hAB htL)
    · rw [hEqM htM]
      change (B t).mkQ (σm • m t) ≠ 0
      exact quotient_smul_nonzero (B t) σm _ hσm (hmn t (hCentralJ (hMM htM)))
    · rw [hEqR htR]
      have htO : t ∈ originalPureCornerOverlap true η :=
        ⟨hRB.trans_le htR.1,htR.2.trans_lt hRA⟩
      have htW : 1-t ∈ Icc a b := ⟨by linarith [htR.2],by linarith [htR.1]⟩
      exact hBlend₁ t htO _ (paste_weight_mem hAB htW)
    · rw [hEq₁ ht₁]
      change (B t).mkQ (σ₁ • signedEdgeCorner G₁ side t) ≠ 0
      rcases hCorner₁.2 t (hRightJ (h11 ht₁)) with
        ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn⟩
      exact quotient_smul_nonzero (B t) σ₁ _ hσ₁ hn

end Poincare4D.ActualNativeWhitneySignedEdgePaste
#print axioms Poincare4D.ActualNativeWhitneySignedEdgePaste.nativeWhitneySignedEdgePasteTarget_holds
