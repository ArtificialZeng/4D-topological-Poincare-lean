import ActualPairedNormalProjection
import ActualBandParallelSlices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTransverseSphereCornerChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming NormalTubeParallelTransversality TransverseSphereIntersections

section NormedIFT
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The genuine C∞ inverse theorem on a true open smoothness domain, with
both maps smooth on their WHOLE resulting open source and target. -/
theorem exists_smooth_ift_chart (f : E→F) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x∈U)
    (hD : (fderiv ℝ f x).IsInvertible) :
    ∃J : OpenPartialHomeomorph E F, x∈J.source ∧ J.source⊆U ∧
      (J : E→F)=f ∧ ContDiffOn ℝ ∞ J J.source ∧
      ContDiffOn ℝ ∞ J.symm J.target := by
  have hfc := (hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx)
  have hn : ∀ᶠz in 𝓝 x,z∈U ∧ (fderiv ℝ f z).IsInvertible :=
    (show ∀ᶠz in 𝓝 x,z∈U from hU.mem_nhds hx).and (hfc.eventually hD.eventually_nhds)
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp hn
  have hfa : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  obtain ⟨A,hA⟩ := hD
  have hd : HasFDerivAt f A.toContinuousLinearMap x := by
    rw [hA]
    exact (hfa.differentiableAt (by simp)).hasFDerivAt
  let J0 := hfa.toOpenPartialHomeomorph f hd (by simp)
  let J := J0.restrOpen V hVo
  have hJ : (J : E→F)=f := rfl
  refine ⟨J,⟨hfa.mem_toOpenPartialHomeomorph_source hd (by simp),hxV⟩,
    (fun z hz => (hV hz.2).1),hJ,?_,?_⟩
  · rw [hJ]
    exact hf.mono (fun z hz => (hV hz.2).1)
  · intro y hy
    have hz := J.map_target hy
    have hzU : J.symm y∈U := (hV hz.2).1
    obtain ⟨B,hB⟩ := (hV hz.2).2
    have hfb : ContDiffAt ℝ ∞ f (J.symm y) := hf.contDiffAt (hU.mem_nhds hzU)
    have hdB : HasFDerivAt J B.toContinuousLinearMap (J.symm y) := by
      rw [hJ,hB]
      exact (hfb.differentiableAt (by simp)).hasFDerivAt
    exact (J.contDiffAt_symm hy hdB (hJ ▸ hfb)).contDiffWithinAt
end NormedIFT

section ProductIFT
variable {r : ℝ}

/-- The actual boundaryless normal-product chart, with no assertion about
boundarylessness of the ambient original regular level. -/
def normalProductChart (w : NormalSphereProduct r) :
    OpenPartialHomeomorph (NormalSphereProduct r) (E2×E2) where
  toPartialEquiv := extChartAt NormalProductModel w
  continuousOn_toFun := continuousOn_extChartAt w
  continuousOn_invFun := continuousOn_extChartAt_symm w
  open_source := isOpen_extChartAt_source w
  open_target := isOpen_extChartAt_target w

/-- True smooth chart from a map on the actual normal product and its actual
invertible differential. It is produced by the ordinary inverse theorem. -/
theorem exists_normal_product_ift_chart (G : NormalSphereProduct r→E2×E2)
    {U : Set (NormalSphereProduct r)} (hU : IsOpen U)
    (hG : ContMDiffOn NormalProductModel 𝓘(ℝ,E2×E2) ∞ G U)
    {w : NormalSphereProduct r} (hw : w∈U)
    (hD : (mfderiv NormalProductModel 𝓘(ℝ,E2×E2) G w).IsInvertible) :
    ∃C : OpenPartialHomeomorph (NormalSphereProduct r) (E2×E2),
      w∈C.source ∧ C.source⊆U ∧ EqOn C G C.source ∧
      ContMDiffOn NormalProductModel 𝓘(ℝ,E2×E2) ∞ C C.source ∧
      ContMDiffOn 𝓘(ℝ,E2×E2) NormalProductModel ∞ C.symm C.target := by
  let κ := normalProductChart w
  let ψ := G ∘ κ.symm
  let L := κ.target ∩ κ.symm ⁻¹' U
  have hL : IsOpen L := κ.symm.isOpen_inter_preimage hU
  have hxκ : w∈κ.source := mem_extChartAt_source (I:=NormalProductModel) w
  have hxL : κ w∈L := ⟨κ.map_source hxκ,by change κ.symm (κ w)∈U; rwa [κ.left_inv hxκ]⟩
  have hψ : ContDiffOn ℝ ∞ ψ L := by
    intro z hz
    have hc := (contMDiffOn_extChartAt_symm (I:=NormalProductModel) (n:=∞) (x:=w) z hz.1).contMDiffAt
      (κ.open_target.mem_nhds hz.1)
    have hg := (hG (κ.symm z) hz.2).contMDiffAt (hU.mem_nhds hz.2)
    exact ((hg.comp z hc).contDiffAt).contDiffWithinAt
  have hGa : ContMDiffAt NormalProductModel 𝓘(ℝ,E2×E2) ∞ G w :=
    (hG w hw).contMDiffAt (hU.mem_nhds hw)
  have hψD : (fderiv ℝ ψ (κ w)).IsInvertible := by
    have hd := represented_derivative_eq_written NormalProductModel 𝓘(ℝ,E2×E2) G w
      (hGa.mdifferentiableAt (by simp))
    have hi : (representDerivative (chartTangentEquiv NormalProductModel w).symm
        (chartTangentEquiv 𝓘(ℝ,E2×E2) (G w))
        (mfderiv NormalProductModel 𝓘(ℝ,E2×E2) G w)).IsInvertible :=
      (ContinuousLinearMap.isInvertible_equiv (f:=chartTangentEquiv 𝓘(ℝ,E2×E2) (G w))).comp
        (hD.comp (ContinuousLinearMap.isInvertible_equiv
          (f:=(chartTangentEquiv NormalProductModel w).symm)))
    rw [hd] at hi
    simpa only [ψ,κ,normalProductChart,writtenInExtChartAt,
      Function.comp_assoc,mfld_simps] using hi
  obtain ⟨J,hxJ,hJL,hJ,hJsm,hJinv⟩ := exists_smooth_ift_chart ψ hL hψ hxL hψD
  let C := κ.trans J
  have hCG : EqOn C G C.source := by
    intro z hz
    change J (κ z)=G z
    rw [hJ]
    exact congrArg G (κ.left_inv hz.1)
  have hCU : C.source⊆U := by
    intro z hz
    have hLz := hJL hz.2
    have hh : κ.symm (κ z)∈U := hLz.2
    rwa [κ.left_inv hz.1] at hh
  refine ⟨C,⟨hxκ,hxJ⟩,hCU,hCG,?_,?_⟩
  · exact (hG.mono hCU).congr hCG
  · intro z hz
    have hzJ : z∈J.target := hz.1
    have hzκ : J.symm z∈κ.target := hz.2
    have hJz := (hJinv z hzJ).contDiffAt (J.open_target.mem_nhds hzJ)
    have hκz := (contMDiffOn_extChartAt_symm (I:=NormalProductModel) (n:=∞) (x:=w)
      (J.symm z) hzκ).contMDiffAt (κ.open_target.mem_nhds hzκ)
    exact (hκz.comp z hJz.contMDiffAt).contMDiffWithinAt
end ProductIFT

section ActualAmbient
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)

/-- A produced simultaneous ambient chart for the two ORIGINAL tube slices.
Its normal coordinates, open domains, inverse and smoothness are conclusions. -/
structure ActualCornerChart (a : NormalBall r) (b : NormalBall s) (p : X) where
  chart : OpenPartialHomeomorph X (E2×E2)
  mem_source : p∈chart.source
  native_interior : (𝓡∂ 4).IsInteriorPoint p
  source_subset : chart.source⊆(O:Set X)∩Q
  coordinate_eq : EqOn chart (pairedNormal O T Q S a b) chart.source
  center_eq : chart p=0
  smooth : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,E2×E2) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,E2×E2) (𝓡∂ 4) ∞ chart.symm chart.target
  first_zero_iff : ∀x∈chart.source,(chart x).1=0 ↔ x∈range (normalSlice O T a)
  second_zero_iff : ∀x∈chart.source,(chart x).2=0 ↔ x∈range (normalSlice Q S b)

/-- Genuine simultaneous ambient straightening at a transverse meeting.
Both tubes and BOTH original slice parameters are retained literally. -/
theorem exists_actual_corner_chart (a : NormalBall r) (b : NormalBall s)
    (u v : CellBoundary 3) (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h) :
    Nonempty (ActualCornerChart O T Q S a b (normalSlice O T a u)) := by
  let w : NormalSphereProduct r := (a,u)
  let G := pairedNormal O T Q S a b ∘ NormalTubeParallelTransversality.wholeTube O T
  let U : Set (NormalSphereProduct r) := NormalTubeParallelTransversality.wholeTube O T ⁻¹' Q
  have hU : IsOpen U := Q.isOpen.preimage (wholeTube_continuous O T)
  have hw : w∈U := by
    change normalSlice O T a u∈Q
    rw [h]
    exact (S (b,v)).property
  have hG : ContMDiffOn NormalProductModel 𝓘(ℝ,E2×E2) ∞ G U := by
    intro z hz
    exact ((pairedNormal_smoothAt O T Q S a b (T z).property hz).comp z
      (NormalTubeParallelTransversality.wholeTube_smooth O T).contMDiffAt).contMDiffWithinAt
  have hD : (mfderiv NormalProductModel 𝓘(ℝ,E2×E2) G w).IsInvertible := by
    have hpO : NormalTubeParallelTransversality.wholeTube O T w∈O := (T w).property
    have hpQ : NormalTubeParallelTransversality.wholeTube O T w∈Q := hw
    have hc := mfderiv_comp w
      ((pairedNormal_smoothAt O T Q S a b hpO hpQ).mdifferentiableAt (by simp))
      ((NormalTubeParallelTransversality.wholeTube_smooth O T).mdifferentiableAt (by simp))
    change mfderiv NormalProductModel 𝓘(ℝ,E2×E2) G w=_ at hc
    rw [hc,← wholeTubeDerivativeAt_eq O T w]
    exact (pairedNormal_derivative_invertible O T Q S a b u v h ht).comp
      (ContinuousLinearMap.isInvertible_equiv (f:=wholeTubeDerivativeAt O T w))
  obtain ⟨C0,hwC,hCU,hCG,hCsm,hCinv⟩ := exists_normal_product_ift_chart G hU hG hw hD
  let j := O.openPartialHomeomorphSubtypeCoe ⟨T w⟩
  have hjtarget : j.target=(O:Set X) := O.openPartialHomeomorphSubtypeCoe_target ⟨T w⟩
  let B := j.symm.trans T.symm.toHomeomorph.toOpenPartialHomeomorph
  let C := B.trans C0
  have hB : ∀z : NormalSphereProduct r,B.symm z=NormalTubeParallelTransversality.wholeTube O T z :=
    fun _ => rfl
  have hpB : normalSlice O T a u∈B.source := by
    change normalSlice O T a u∈j.target ∧ _
    exact ⟨by rw [hjtarget]; exact (T w).property,trivial⟩
  have hBw : B (normalSlice O T a u)=w := by
    change T.symm (j.symm (normalSlice O T a u))=w
    have hj : j.symm (normalSlice O T a u)=T w :=
      Subtype.ext (j.right_inv (by rw [hjtarget]; exact (T w).property))
    rw [hj,T.symm_apply_apply]
  have hpC : normalSlice O T a u∈C.source := by
    change normalSlice O T a u∈B.source ∧ B (normalSlice O T a u)∈C0.source
    exact ⟨hpB,by rw [hBw]; exact hwC⟩
  have hCsub : C.source⊆(O:Set X)∩Q := by
    intro x hx
    have hxO : x∈O := by
      have hh := hx.1.1
      change x∈j.target at hh
      rwa [hjtarget] at hh
    have hxQ := hCU hx.2
    change NormalTubeParallelTransversality.wholeTube O T (B x)∈Q at hxQ
    rw [← hB,B.left_inv hx.1] at hxQ
    exact ⟨hxO,hxQ⟩
  have hCe : EqOn C (pairedNormal O T Q S a b) C.source := by
    intro x hx
    change C0 (B x)=_
    have hh : B x∈C0.source := hx.2
    rw [hCG hh]
    change pairedNormal O T Q S a b (NormalTubeParallelTransversality.wholeTube O T (B x))=_
    rw [← hB,B.left_inv hx.1]
  refine ⟨{ chart := C
            mem_source := hpC
            native_interior := wholeTube_isInteriorPoint O T w
            source_subset := hCsub
            coordinate_eq := hCe
            center_eq := ?_
            smooth := ?_
            inverse_smooth := ?_
            first_zero_iff := ?_
            second_zero_iff := ?_ }⟩
  · rw [hCe hpC]
    apply Prod.ext
    · change ambientNormal O T (NormalTubeParallelTransversality.wholeTube O T w)-a.val=0
      rw [ambientNormal_wholeTube]
      exact sub_self _
    · change ambientNormal Q S (normalSlice O T a u)-b.val=0
      rw [h]
      change ambientNormal Q S (NormalTubeParallelTransversality.wholeTube Q S (b,v))-b.val=0
      rw [ambientNormal_wholeTube]
      exact sub_self _
  · apply ContMDiffOn.congr _ hCe
    intro x hx
    exact (pairedNormal_smoothAt O T Q S a b (hCsub hx).1 (hCsub hx).2).contMDiffWithinAt
  · intro z hz
    have hci := (hCinv z hz.1).contMDiffAt (C0.open_target.mem_nhds hz.1)
    have hc := (NormalTubeParallelTransversality.wholeTube_smooth O T).contMDiffAt.comp z hci
    exact hc.contMDiffWithinAt
  · intro x hx
    rw [hCe hx]
    change ambientNormal O T x-a.val=0 ↔ _
    rw [sub_eq_zero]
    exact ambientNormal_eq_iff_mem_slice O T a (hCsub hx).1
  · intro x hx
    rw [hCe hx]
    change ambientNormal Q S x-b.val=0 ↔ _
    rw [sub_eq_zero]
    exact ambientNormal_eq_iff_mem_slice Q S b (hCsub hx).2
end ActualAmbient

section OriginalBand
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c₂ c₃ : ℝ}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2∈Icc a b)
  (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
  (h₃ : c₃-handleHeight D₃∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

set_option backward.isDefEq.respectTransparency false in
/-- Direct original-D/B ambient corner chart at an actual transverse meeting
of the SAME parallel belt slice and the ORIGINAL transported attaching sphere.
The second normal tube and its zero-section identity are internally supplied. -/
theorem exists_actual_band_corner_chart (a' : NormalBall (handleRadius D₂))
    (u v : CellBoundary 3) :
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    let O₂ := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let O₃ := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let T₂ := bandBeltTube D₂ h₂ B t ht
    let T₃ := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∀(h : actualBandParallelBeltSphere D₂ h₂ B t ht a' u=bandAttachingSphere D₃ h₃ B t ht v),
      MeetTransverseAt (actualBandParallelBeltSphere D₂ h₂ B t ht a')
        (bandAttachingSphere D₃ h₃ B t ht) u v h →
      ∃C : ActualCornerChart O₂ T₂ O₃ T₃ a' z₃
          (actualBandParallelBeltSphere D₂ h₂ B t ht a' u),
        (∀x∈C.chart.source,(C.chart x).1=0 ↔
          x∈range (actualBandParallelBeltSphere D₂ h₂ B t ht a')) ∧
        (∀x∈C.chart.source,(C.chart x).2=0 ↔
          x∈range (bandAttachingSphere D₃ h₃ B t ht)) := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let O₂ := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let O₃ := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let T₂ := bandBeltTube D₂ h₂ B t ht
  let T₃ := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  dsimp only
  intro h htrans
  have hzero : normalSlice O₃ T₃ z₃=bandAttachingSphere D₃ h₃ B t ht :=
    bandAttachingTube_zero_section D₃ h₃ B t ht
  have hraw : normalSlice O₂ T₂ a' u=normalSlice O₃ T₃ z₃ v :=
    h.trans (congrFun hzero v).symm
  have htRaw : MeetTransverseAt (normalSlice O₂ T₂ a') (normalSlice O₃ T₃ z₃) u v hraw := by
    simpa only [hzero,actualBandParallelBeltSphere] using htrans
  obtain ⟨C⟩ := exists_actual_corner_chart O₂ T₂ O₃ T₃ a' z₃ u v hraw htRaw
  refine ⟨C,C.first_zero_iff,?_⟩
  intro x hx
  simpa only [hzero] using C.second_zero_iff x hx
end OriginalBand

end Poincare4D.ActualTransverseSphereCornerChart
