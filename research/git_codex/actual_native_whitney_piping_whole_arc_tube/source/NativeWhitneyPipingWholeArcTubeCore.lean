import NativeWhitneyPipingWholeArcTubeLiteral
import NativeWorkingMapSmooth
import ExteriorIsolation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingWholeArcTube
open NativeInteriorWorkingRegion
open ManifoldArcRealization (ArcModel ArcParameters)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)

/-- Saturate only the unused exterior of the real source. Every original arc
parameter keeps a genuine open identity germ. -/
theorem interval_saturation {U : Set ℝ} (hU : IsOpen U)
    (hKU : Icc (0 : ℝ) 1 ⊆ U) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, σ t ∈ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ =ᶠ[𝓝 t] id := by
  have hK : closedBall (1/2 : ℝ) (1/2) ⊆ U := by
    rw [Real.closedBall_eq_Icc,show (1/2 : ℝ)-1/2 = 0 by ring,
      show (1/2 : ℝ)+1/2 = 1 by ring]
    exact hKU
  obtain ⟨δ,hδ,hd⟩ := (isCompact_closedBall (1/2 : ℝ) (1/2)).exists_thickening_subset_open hU hK
  rw [thickening_closedBall hδ (by norm_num : (0:ℝ) ≤ 1/2) (1/2 : ℝ)] at hd
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/2+δ/3,1/2+2*δ/3,by positivity,by linarith⟩
  let σ : ℝ → ℝ := fun t => 1/2 + b t * (t-1/2)
  have hs : ContDiff ℝ ∞ σ := contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hr (t : ℝ) : σ t ∈ ball (1/2 : ℝ) (1/2+2*δ/3) := by
    by_cases ht : t ∈ ball (1/2 : ℝ) (1/2+2*δ/3)
    · rw [mem_ball,Real.dist_eq] at ht ⊢
      change |(1/2 + b t * (t-1/2))-1/2| < 1/2+2*δ/3
      have he : (1/2 + b t * (t-1/2))-1/2 = b t * (t-1/2) := by ring
      rw [he,abs_mul,abs_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b.le_one) ht
    · have hz : b t = 0 := b.zero_of_le_dist (le_of_not_gt ht)
      simp only [σ,hz,zero_mul,add_zero,mem_ball,dist_self]
      positivity
  have heq : EqOn σ id (ball (1/2 : ℝ) (1/2+δ/3)) := by
    intro t ht
    have hb : b t = 1 := b.one_of_mem_closedBall (ball_subset_closedBall ht)
    simp [σ,hb]
  refine ⟨σ,hs,fun t => hd (ball_subset_ball (by linarith) (hr t)),?_⟩
  intro t ht
  have htball : t ∈ ball (1/2 : ℝ) (1/2+δ/3) := by
    rw [Real.ball_eq_Ioo]
    constructor <;> linarith [ht.1,ht.2]
  exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds htball) heq

/-- The genuine native interior inclusion is a partial diffeomorphism with
its entire original working region as source. -/
theorem nativeWorkingInclusionChart
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (V : Opens (nativeInteriorOpen X)) [Nonempty V] :
    let := nativeInteriorAtlas X
    ∃ P : PartialDiffeomorph IFour JFour V X ∞,
      P.source = univ ∧ ∀ v : V, P v = v.val.val := by
  let := nativeInteriorAtlas X
  let := nativeInteriorIsManifold X
  let inc : V → X := fun v => v.val.val
  have hi : IsLocalDiffeomorph IFour JFour ∞ inc :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (native_interior_inclusion_localDiffeomorph X)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I:=IFour) V)
  have ho : IsOpenEmbedding inc :=
    (nativeInteriorOpen X).isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
  let e := ho.toOpenPartialHomeomorph inc
  let P : PartialDiffeomorph IFour JFour V X ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hi.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rintro y hy
        have hyRange : y ∈ range inc := by
          rw [← ho.toOpenPartialHomeomorph_target inc]
          exact hy
        obtain ⟨x,rfl⟩ := hyRange
        obtain ⟨Φ,hx,hΦ⟩ := hi x
        have htarget : inc x ∈ Φ.target := by
          rw [hΦ hx]
          exact Φ.map_source hx
        have heq : EqOn e.symm Φ.symm Φ.target := by
          intro z hz
          have hRight : inc (Φ.symm z) = z :=
            (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
          have hzrange : z ∈ range inc := ⟨Φ.symm z,hRight⟩
          apply ho.injective
          exact (ho.toOpenPartialHomeomorph_right_inv inc hzrange).trans hRight.symm
        exact ((Φ.symm.contMDiffOn.congr heq).contMDiffAt
          (Φ.open_target.mem_nhds htarget)).contMDiffWithinAt }
  exact ⟨P,rfl,fun _ => rfl⟩

/-- Build the actual whole original arc tube using only its finite native
working region; the whole closed tube avoids the given actual compact set. -/
theorem nativeWholeArcTubeTarget_holds : nativeWholeArcTubeTarget := by
  intro X _ _ _ _ Γ hΓ hint hreg hinj Q hQ hdisj
  let ΓK : C(Icc (0 : ℝ) 1,nativeInteriorOpen X) :=
    ⟨fun t => ⟨Γ t.val,hint t.val t.property⟩,
      (hΓ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let := nativeInteriorAtlas X
  let := nativeInteriorIsManifold X
  obtain ⟨V,hKV,hSC,_hmetric,_hcoherent,hi⟩ :=
    nativeFiniteWorkingRegionTarget_holds X (range ΓK) (isCompact_range ΓK.continuous)
  let : SecondCountableTopology V := hSC
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace EFour _
  let : SigmaCompactSpace V := inferInstance
  let U : Set X := Subtype.val '' (V : Set (nativeInteriorOpen X))
  have hU : IsOpen U := (nativeInteriorOpen X).isOpen.isOpenMap_subtype_val _ V.isOpen
  have hΓU : Icc (0 : ℝ) 1 ⊆ Γ ⁻¹' U := by
    intro t ht
    exact ⟨ΓK ⟨t,ht⟩,hKV (mem_range_self _),rfl⟩
  obtain ⟨σ,hσ,hσU,hσid⟩ := interval_saturation (hU.preimage hΓ.continuous) hΓU
  let ΓV : ℝ → V := nativeWorkingLift V (Γ ∘ σ) hσU
  have hs : ContMDiff 𝓘(ℝ,ℝ) IFour ∞ ΓV :=
    native_working_map_smooth V ΓV (hΓ.comp hσ.contMDiff)
  have hgerm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (fun s => (ΓV s).val.val) =ᶠ[𝓝 t] Γ := by
    filter_upwards [hσid t ht] with s hs
    change Γ (σ s) = Γ s
    exact congrArg Γ hs
  have haxis (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (ΓV t).val.val = Γ t :=
    (hgerm t ht).self_of_nhds
  have hrv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      mfderiv 𝓘(ℝ,ℝ) IFour ΓV t (1:ℝ) ≠ 0 := by
    intro hz
    have hc := mfderiv_comp t ((hi (ΓV t)).mdifferentiableAt (by simp))
      ((hs t).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,ℝ) JFour (fun s => (ΓV s).val.val) t =
      (mfderiv IFour JFour (fun v : V => v.val.val) (ΓV t)).comp
        (mfderiv 𝓘(ℝ,ℝ) IFour ΓV t) at hc
    rw [(hgerm t ht).mfderiv_eq] at hc
    apply hreg t ht
    apply (tangentSpaceCast JFour (Γ t) ((ΓV t).val.val)).injective
    have he : tangentSpaceCast JFour (Γ t) ((ΓV t).val.val)
        (mfderiv 𝓘(ℝ,ℝ) JFour Γ t (1:ℝ)) =
      mfderiv IFour JFour (fun v : V => v.val.val) (ΓV t)
        (mfderiv 𝓘(ℝ,ℝ) IFour ΓV t (1:ℝ)) := DFunLike.congr_fun hc (1:ℝ)
    simp only [he,hz,map_zero]
  have hiv : InjOn ΓV (Icc (0:ℝ) 1) := by
    intro t ht s hs h
    apply hinj ht hs
    rw [← haxis t ht,← haxis s hs,h]
  let A : Set V := {v | v.val.val ∉ Q}
  have hA : IsOpen A := hQ.isClosed.isOpen_compl.preimage
    (continuous_subtype_val.comp continuous_subtype_val)
  have hΓA (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ΓV t ∈ A := by
    change (ΓV t).val.val ∉ Q
    rw [haxis t ht]
    exact fun h => Set.disjoint_left.mp hdisj h ⟨t,ht,rfl⟩
  obtain ⟨T,r,hr,htaxis,hbox,hemb,hclear⟩ :=
    RegularEmbeddedArcTube.exists_closed_tube_around_regular_arc IFour ΓV hs hrv hiv hA hΓA
  let : Nonempty V := ⟨ΓV 0⟩
  obtain ⟨J,hJsrc,hJ⟩ := nativeWorkingInclusionChart X V
  let P := T.trans J
  have hP (z : ArcParameters) : P z = (T z).val.val := by
    change J (T z) = (T z).val.val
    exact hJ _
  have hPbox (q : ClosedArcTubeDomain r) : (q.1.val,q.2.val) ∈ P.source := by
    change (q.1.val,q.2.val) ∈ T.source ∩ T ⁻¹' J.source
    exact ⟨hbox q,by rw [hJsrc]; trivial⟩
  refine ⟨P,r,hr,?_,?_,hPbox,?_,?_,?_⟩
  · intro t ht
    rw [hP,htaxis]
    exact haxis t ht
  · intro t ht
    filter_upwards [hgerm t ht] with s hs
    rw [hP,htaxis]
    exact hs
  · have hc : Continuous (fun q : ClosedArcTubeDomain r => P (q.1.val,q.2.val)) :=
      P.toOpenPartialHomeomorph.continuousOn.comp_continuous (by fun_prop) hPbox
    apply hc.isClosedEmbedding
    intro a b hab
    have he := P.toPartialEquiv.injOn (hPbox a) (hPbox b) hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · intro q
    rw [hP]
    exact hclear q
  · intro z _
    rw [hP]
    exact (T z).val.property

/-- Actual piping geometry is consumed on its SAME curve, with no reselected
arc or global ambient work-space assumption. -/
theorem nativeWhitneyPipingWholeArcTubeTarget_holds : nativeWhitneyPipingWholeArcTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D β p y t₀ B γ harc hint Q hQ hdisj
  rcases harc with ⟨h0,h1,hinj,hγ,hreg,hinter,hheight,hpos,hphys,hphysreg,hemb,
    hfiber,hstart,hend,hcap,himage,havoid⟩
  apply nativeWholeArcTubeTarget_holds X (β ∘ γ) hphys ?_ hphysreg ?_ Q hQ hdisj
  · intro t ht
    apply hint
    have hClosed : IsClosed (γ ⁻¹' complexLens) :=
      compact_complexLens.isClosed.preimage hγ.continuous
    have hIco : Ico (0 : ℝ) 1 ⊆ γ ⁻¹' complexLens := by
      intro s hs
      change γ s ∈ complexLens
      exact interior_subset (hinter s hs)
    apply closure_minimal hIco hClosed
    rwa [closure_Ico zero_ne_one]
  · intro t ht s hs h
    have he : (⟨t,ht⟩ : Icc (0:ℝ) 1) = ⟨s,hs⟩ := hemb.injective h
    exact congrArg Subtype.val he

end Poincare4D.ActualNativeWhitneyPipingWholeArcTube
#print axioms Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWholeArcTubeTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyPipingWholeArcTube.nativeWhitneyPipingWholeArcTubeTarget_holds
