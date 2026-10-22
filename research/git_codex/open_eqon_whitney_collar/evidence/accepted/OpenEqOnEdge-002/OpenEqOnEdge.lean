import OpenEqOnTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.OpenEqOnWhitneyCollar
open ActualMatchedWhitneyCollar
open SmoothSignedWhitneyBoundaries
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

-- Exact original paste proof, strengthened only by retaining its three EqOn witnesses.
private theorem join_plateau_middle {r : ℝ} {last : Bool} {η : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O T a γ u v} {hw : η≤P.width}
    {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {ν : E2}
    (J : ActualTubeJoin last η O T a γ P hw K params f ν) (d : X)
    {z : Plane} (hz : z∈joinOpen J) (ht : η/2≤cornerTime last z.2) :
    joinExtension J d z=extendOpen (normalRibbonStrip P.width) (fun x=>(P.map x).val) d z := by
  obtain ⟨q,hq,hqval⟩ := hz
  let x : J.domain := ⟨q,hq⟩
  rw [←hqval,join_extension_apply J d x,J.middle x (by simpa only [x,hqval] using ht)]
  unfold restrictedBridge
  exact (extend_open_apply (normalRibbonStrip P.width) (fun x=>(P.map x).val) d _).symm

private theorem join_plateau_corner {r : ℝ} {last : Bool} {η : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O T a γ u v} {hw : η≤P.width}
    {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {ν : E2}
    (J : ActualTubeJoin last η O T a γ P hw K params f ν) (d : X)
    {z : Plane} (hz : z∈joinOpen J) (ht : cornerTime last z.2≤η/4) :
    joinExtension J d z=K (params z) := by
  obtain ⟨q,hq,hqval⟩ := hz
  let x : J.domain := ⟨q,hq⟩
  rw [←hqval,join_extension_apply J d x]
  exact J.corner x (by simpa only [x,hqval] using ht)

theorem complete_edge_open_from_actual_joins {r : ℝ} {η δ : ℝ} (hη : 0<η) (hsmall : η≤1/12)
    (hδ : 0<δ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) (hw : η≤P.width) (hδP : δ≤P.width)
    {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane} {f₀ f₁ : ℝ→E2} {ν₀ ν₁ : E2}
    (J₀ : ActualTubeJoin false η O T a γ P hw K₀ params₀ f₀ ν₀)
    (J₁ : ActualTubeJoin true η O T a γ P hw K₁ params₁ f₁ ν₁)
    (d : X)
    (hstrip : ∀ σ t,|σ|<δ → t∈Icc (η/32) (3*η/4) →
      (σ,t)∈regularJoinOpen J₀ d ∧ (σ,1-t)∈regularJoinOpen J₁ d) :
    ∃ E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁,
      EdgeOpenIdentities E (joinExtension J₀ d)
        (extendOpen (normalRibbonStrip P.width) (fun z=>(P.map z).val) d) (joinExtension J₁ d) := by
  let D : Set Plane := edgeRibbonDomain δ η
  let U₀ : Set Plane := D∩{z | z.2<3*η/4}
  let U₁ : Set Plane := D∩{z | 1-3*η/4<z.2}
  let UM : Set Plane := D∩{z | z.2∈Ioo (η/2) (1-η/2)}
  have hD : IsOpen D := (edgeRibbonDomain δ η).isOpen
  have hU₀ : IsOpen U₀ := hD.inter (isOpen_Iio.preimage continuous_snd)
  have hU₁ : IsOpen U₁ := hD.inter (isOpen_Ioi.preimage continuous_snd)
  have hUM : IsOpen UM := hD.inter (isOpen_Ioo.preimage continuous_snd)
  let H₀ := joinExtension J₀ d
  let H₁ := joinExtension J₁ d
  let HM := extendOpen (normalRibbonStrip P.width) (fun z=>(P.map z).val) d
  have h0mem {z : Plane} (hz : z∈U₀) : z∈regularJoinOpen J₀ d := by
    exact (hstrip z.1 z.2 (abs_lt.mpr hz.1.1) ⟨by linarith [hz.1.2.1],le_of_lt hz.2⟩).1
  have h1mem {z : Plane} (hz : z∈U₁) : z∈regularJoinOpen J₁ d := by
    have hz2 : 1-3*η/4<z.2 := hz.2
    have ht : 1-z.2∈Icc (η/32) (3*η/4) := ⟨by linarith [hz.1.2.2],by linarith⟩
    have H := (hstrip z.1 (1-z.2) (abs_lt.mpr hz.1.1) ht).2
    simpa only [show (1:ℝ)-(1-z.2)=z.2 by ring] using H
  have hmiddle {z : Plane} (hz : z∈D) : z∈normalRibbonStrip P.width :=
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,trivial⟩
  have h0s : ContMDiffOn planeModel (𝓡∂ 4) ∞ H₀ U₀ :=
    (join_extension_smooth J₀ d).mono (fun _ hz=>(regular_join_rank J₀ d (h0mem hz)).1)
  have h1s : ContMDiffOn planeModel (𝓡∂ 4) ∞ H₁ U₁ :=
    (join_extension_smooth J₁ d).mono (fun _ hz=>(regular_join_rank J₁ d (h1mem hz)).1)
  have h0r : ∀ z∈U₀,Injective (mfderiv planeModel (𝓡∂ 4) H₀ z) :=
    fun _ hz=>(regular_join_rank J₀ d (h0mem hz)).2
  have h1r : ∀ z∈U₁,Injective (mfderiv planeModel (𝓡∂ 4) H₁ z) :=
    fun _ hz=>(regular_join_rank J₁ d (h1mem hz)).2
  have hPs : ContMDiff planeModel (𝓡∂ 4) ∞ (fun z=>(P.map z).val) :=
    (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp P.smooth
  have hMs : ContMDiffOn planeModel (𝓡∂ 4) ∞ HM UM :=
    (extend_open_smooth (normalRibbonStrip P.width) _ d hPs).mono (fun _ hz=>hmiddle hz.1)
  have hMr : ∀ z∈UM,Injective (mfderiv planeModel (𝓡∂ 4) HM z) := by
    intro z hz
    apply extend_open_rank (normalRibbonStrip P.width) _ d hPs (hmiddle hz.1)
    apply P.rank
    have ht : z.2∈Ioo (η/2) (1-η/2) := hz.2
    constructor <;> dsimp <;> linarith [ht.1,ht.2]
  have h0M : EqOn H₀ HM (U₀∩UM) := by
    intro z hz
    exact join_plateau_middle J₀ d (regular_join_rank J₀ d (h0mem hz.1)).1 (le_of_lt hz.2.2.1)
  have h1M : EqOn H₁ HM (U₁∩UM) := by
    intro z hz
    exact join_plateau_middle J₁ d (regular_join_rank J₁ d (h1mem hz.1)).1 (by change η/2≤1-z.2; linarith [hz.2.2.2])
  have hdis {z : Plane} (h0 : z∈U₀) (h1 : z∈U₁) : False := by
    have h0t : z.2<3*η/4 := h0.2
    have h1t : 1-3*η/4<z.2 := h1.2
    linarith
  obtain ⟨G,hG0,hGM,hGs,hGr⟩ := glue_open_immersions U₀ UM hU₀ hUM H₀ HM h0s hMs h0r hMr h0M
  have hG1 : EqOn G H₁ ((U₀∪UM)∩U₁) := by
    intro z hz
    rcases hz.1 with h0|hm
    · exact False.elim (hdis h0 hz.2)
    · exact (hGM hm).trans (h1M ⟨hz.2,hm⟩).symm
  obtain ⟨H,hHG,hH1,hHs,hHr⟩ := glue_open_immersions (U₀∪UM) U₁ (hU₀.union hUM) hU₁
    G H₁ hGs h1s hGr h1r hG1
  have hH0 : EqOn H H₀ U₀ := fun _ hz=>(hHG (Or.inl hz)).trans (hG0 hz)
  have hHM : EqOn H HM UM := fun _ hz=>(hHG (Or.inr hz)).trans (hGM hz)
  have hcover : D⊆(U₀∪UM)∪U₁ := by
    intro z hz
    by_cases h0 : z.2<3*η/4
    · exact Or.inl (Or.inl ⟨hz,h0⟩)
    by_cases h1 : 1-3*η/4<z.2
    · exact Or.inr ⟨hz,h1⟩
    exact Or.inl (Or.inr ⟨hz,⟨by linarith,by linarith⟩⟩)
  refine ⟨{map:=H,smooth:=hHs.mono hcover,rank:=fun z hz=>hHr z (hcover hz),edge:=?_,zero:=?_,one:=?_},⟨hH0,hHM,hH1⟩⟩
  · intro t ht
    have hzD : (0,t)∈D := ⟨⟨by linarith,by linarith⟩,ht⟩
    rcases hcover hzD with (hz0|hzm)|hz1
    · rw [hH0 hz0]
      have hh : t<3*η/4 := hz0.2
      exact join_extension_edge J₀ d ⟨by change -η<t; linarith [ht.1],by change t<η; linarith⟩
    · rw [hHM hzm]
      have hx := extend_open_apply (normalRibbonStrip P.width) (fun z=>(P.map z).val) d ⟨(0,t),hmiddle hzD⟩
      exact hx.trans (P.edge t)
    · rw [hH1 hz1]
      have hh : 1-3*η/4<t := hz1.2
      exact join_extension_edge J₁ d ⟨by change -η<1-t; linarith [ht.2],by change 1-t<η; linarith⟩
  · intro z hz ht
    have hz0 : z∈U₀ := ⟨hz,show z.2<3*η/4 from by linarith⟩
    rw [hH0 hz0]
    exact join_plateau_corner J₀ d (regular_join_rank J₀ d (h0mem hz0)).1 ht
  · intro z hz ht
    have hz1 : z∈U₁ := ⟨hz,show 1-3*η/4<z.2 from by linarith⟩
    rw [hH1 hz1]
    exact join_plateau_corner J₁ d (regular_join_rank J₁ d (h1mem hz1)).1 ht

theorem openEdgeTarget_holds : openEdgeTarget (X:=X) := by
  intro r η δ hη hsmall hδ O T a γ u v P hw hδP K₀ K₁ params₀ params₁ f₀ f₁ ν₀ ν₁ J₀ J₁ d hstrip
  exact complete_edge_open_from_actual_joins hη hsmall hδ O T a γ P hw hδP J₀ J₁ d hstrip

end Poincare4D.OpenEqOnWhitneyCollar
