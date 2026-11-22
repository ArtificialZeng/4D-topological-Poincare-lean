import I3AFlowStrip
import I3ALocalImmersion
import I3AL3Split
import H1I3InitialStripRank

/-!
# H1 Improvement 3 — Unconditional Proof of L2 (`MarkedStripGermLeaf U`)

Lifts `ProductFlowStrip` smoothly to `W U`, proves rank 2 and local injectivity on a
uniform positive strip via `OriginalMarkedNormalField.initial_strip_rank` and
`local_immersion_inj_and_rank`, and proves `markedStripGermLeaf_holds : MarkedStripGermLeaf U`
along with its unconditional annulus, collar-filling, and L3/I3 reduction corollaries.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I3A
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.ODE
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus I3RelativeNormal
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {s : Side} {p q : W U} {R : OriginalRealization U} {m b : ℕ}
  {X : Set (W U)} {N : NeatFrontier U X} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

private def toUnitProd (q : P × ℝ) : P × unitInterval :=
  (q.1, projIcc 0 1 zero_le_one q.2)

def ProductFlowStrip.lift {S : OriginalMarkedNormalField E K} (F : ProductFlowStrip S)
    (u : Circle × ℝ) : W U :=
  if h : toUnitProd (F.flow u) ∈ CappedBoundary.cappedOpen U then
    ⟨toUnitProd (F.flow u), h⟩
  else diskBoundaryRead E K u.1

theorem ProductFlowStrip.lift_mem_capped {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) {u : Circle × ℝ} (hu : u ∈ radialDomain F.w₀) :
    toUnitProd (F.flow u) ∈ CappedBoundary.cappedOpen U ∧
      0 ≤ (F.flow u).2 ∧ (F.flow u).2 ≤ 1 := by
  rcases eq_or_lt_of_le hu.2.1 with h0 | hpos
  · have hu0 : u = (u.1, 0) := Prod.ext rfl h0.symm
    rw [hu0, F.flow_zero]
    have hb : toUnitProd (capInProduct (diskBoundaryRead E K u.1)) = (diskBoundaryRead E K u.1).val := by
      refine Prod.ext rfl (Subtype.ext ?_)
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one (diskBoundaryRead E K u.1).val.2.2)
    rw [hb]
    exact ⟨(diskBoundaryRead E K u.1).2, (diskBoundaryRead E K u.1).val.2.2.1,
      (diskBoundaryRead E K u.1).val.2.2.2⟩
  · have hint := F.flow_interior u.1 u.2 ⟨hpos, hu.2.2⟩
    have hlt1 : (toUnitProd (F.flow u)).2 < 1 := by
      change projIcc 0 1 zero_le_one (F.flow u).2 < 1
      rw [Subtype.mk_lt_mk]
      exact (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hint.1.le, hint.2.le⟩)).symm ▸ hint.2
    exact ⟨Or.inl hlt1, hint.1.le, hint.2.le⟩

theorem ProductFlowStrip.capInProduct_lift {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) {u : Circle × ℝ} (hu : u ∈ radialDomain F.w₀) :
    capInProduct (F.lift u) = F.flow u := by
  obtain ⟨hcap, h0, h1⟩ := F.lift_mem_capped hu
  unfold lift capInProduct haPi haHeight
  split_ifs
  exact Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩))

theorem ProductFlowStrip.lift_zero {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) (z : Circle) : F.lift (z, 0) = diskBoundaryRead E K z :=
  capInProduct_embedding.injective
    ((F.capInProduct_lift ⟨mem_univ _, le_rfl, F.w₀_pos.le⟩).trans (F.flow_zero z))

theorem ProductFlowStrip.lift_interior {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) {u : Circle × ℝ} (hu : u ∈ radialDomain F.w₀) (hpos : 0 < u.2) :
    F.lift u ∈ interiorStratum U := by
  have hint := F.flow_interior u.1 u.2 ⟨hpos, hu.2.2⟩
  have hh : ((F.lift u).val.2 : ℝ) = (F.flow u).2 := congrArg Prod.snd (F.capInProduct_lift hu)
  exact interiorStratum_of_depth (hh.symm ▸ hint.1) (hh.symm ▸ hint.2)

theorem ProductFlowStrip.lift_smooth {S : OriginalMarkedNormalField E K}
    (F : ProductFlowStrip S) :
    ContMDiffOn radialModel nativeModel ∞ F.lift (radialDomain F.w₀) := by
  intro u₀ hu₀
  let e := openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨F.lift u₀⟩
  have hj : ContMDiffOn productModel nativeModel ∞ (toUnitProd (P := P)) (univ ×ˢ Icc 0 1) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp contMDiffOn_snd
      (fun _ hq => hq.2))
  have hcomp : ContMDiffOn radialModel nativeModel ∞ (toUnitProd ∘ F.flow) (radialDomain F.w₀) :=
    hj.comp F.flow_smooth.contMDiffOn (fun u hu => ⟨mem_univ _, (F.lift_mem_capped hu).2⟩)
  have hmaps : MapsTo (toUnitProd ∘ F.flow) (radialDomain F.w₀) e.target := fun u hu => by
    rw [openSubtypePartialDiffeomorph_target]
    exact (F.lift_mem_capped hu).1
  refine ((e.contMDiffOn_invFun.comp hcomp hmaps).congr ?_) u₀ hu₀
  intro u hu
  apply Subtype.ext
  unfold lift
  split_ifs with h
  · exact (e.right_inv' (hmaps hu)).symm
  · exact absurd (F.lift_mem_capped hu).1 h

/-- Unconditional proof of Leaf L2 (`MarkedStripGermLeaf U`) via the product flow strip. -/
theorem markedStripGermLeaf_holds : MarkedStripGermLeaf U := by
  intro s p q R m b X N L A T D E K
  obtain ⟨S⟩ := original_marked_normal_field E K
  obtain ⟨F⟩ := exists_productFlowStrip S
  have hU := radialDomain_uniqueMDiff F.w₀_pos
  have hcomp_deriv (u : Circle × ℝ) (hu : u ∈ radialDomain F.w₀) :
      (mfderiv nativeModel productModel capInProduct (F.lift u)).comp
          (mfderivWithin radialModel nativeModel F.lift (radialDomain F.w₀) u) =
        mfderiv radialModel productModel F.flow u := by
    have h1 := mfderivWithin_comp u
      ((capInProduct_smooth.mdifferentiableAt (by simp) (x := F.lift u)).mdifferentiableWithinAt (s := univ))
      ((F.lift_smooth u hu).mdifferentiableWithinAt (by simp))
      (mapsTo_univ _ _) (hU u hu)
    rw [mfderivWithin_univ] at h1
    have he : EqOn (capInProduct ∘ F.lift) F.flow (radialDomain F.w₀) :=
      fun x hx => F.capInProduct_lift hx
    rw [← h1, mfderivWithin_congr_of_mem he hu,
      mfderivWithin_eq_mfderiv (hU u hu) (F.flow_smooth.mdifferentiableAt (by simp))]
    apply ContinuousLinearMap.ext; intro v; rfl
  have hrank0 (z : Circle) : Injective (mfderiv radialModel productModel F.flow (z, 0)) := by
    have hz0 : (z, (0 : ℝ)) ∈ radialDomain F.w₀ := ⟨mem_univ _, le_rfl, F.w₀_pos.le⟩
    have hcast : ∀ (w₁ w₂ : W U), w₁ = w₂ → ∀ v : NativeVector,
        mfderiv nativeModel productModel capInProduct w₁ v =
          mfderiv nativeModel productModel capInProduct w₂ v := by
      rintro w _ rfl _; rfl
    have hcol1 : ∀ x : TangentSpace (𝓡 1) z,
        mfderivWithin radialModel nativeModel F.lift (radialDomain F.w₀) (z, 0) (x, 0) =
          mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z x := by
      intro x
      apply capInProduct_rank (F.lift (z, 0))
      have hc := congrArg (fun L => L (x, 0)) (hcomp_deriv (z, 0) hz0)
      change mfderiv nativeModel productModel capInProduct (F.lift (z, 0)) _ =
        mfderiv radialModel productModel F.flow (z, 0) (x, 0) at hc
      refine hc.trans ?_
      let ι : Circle → Circle × ℝ := fun w => (w, 0)
      have hι : ContMDiff (𝓡 1) radialModel ∞ ι := contMDiff_id.prodMk contMDiff_const
      have hι_d : mfderiv (𝓡 1) radialModel ι z x = ((x : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) := by
        have hpm := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓡 1) (x := z))
          (mdifferentiableAt_const (I := 𝓡 1) (I' := 𝓘(ℝ)) (c := (0 : ℝ)) (x := z))
        refine (congrArg (fun L => L x) hpm).trans ?_
        change (mfderiv (𝓡 1) (𝓡 1) id z x, mfderiv (𝓡 1) 𝓘(ℝ) (fun _ => (0 : ℝ)) z x) = _
        simp [mfderiv_id, mfderiv_const]; rfl
      refine (congrArg (mfderiv radialModel productModel F.flow (z, 0)) hι_d.symm).trans ?_
      have hcm := mfderiv_comp z (F.flow_smooth.mdifferentiableAt (by simp) (x := (z, 0)))
        (hι.mdifferentiableAt (by simp) (x := z))
      have hfeq : F.flow ∘ ι = capInProduct ∘ diskBoundaryRead E K := funext F.flow_zero
      rw [hfeq] at hcm
      have hres := congrArg (fun L => L x) hcm
      change mfderiv (𝓡 1) productModel (capInProduct ∘ diskBoundaryRead E K) z x =
        mfderiv radialModel productModel F.flow (z, 0) (mfderiv (𝓡 1) radialModel ι z x) at hres
      rw [← hres, mfderiv_comp z (capInProduct_smooth.mdifferentiableAt (by simp))
        ((diskBoundaryRead_smooth E K).mdifferentiableAt (by simp))]
      exact hcast _ _ (F.lift_zero z).symm _
    have hcol2 : mfderivWithin radialModel nativeModel F.lift (radialDomain F.w₀) (z, 0) (0, 1) =
        (S.field z).2 := by
      apply capInProduct_rank (F.lift (z, 0))
      have hc := congrArg (fun L => L (0, 1)) (hcomp_deriv (z, 0) hz0)
      change mfderiv nativeModel productModel capInProduct (F.lift (z, 0)) _ =
        mfderiv radialModel productModel F.flow (z, 0) (0, 1) at hc
      refine hc.trans ?_
      let ι : ℝ → Circle × ℝ := fun t => (z, t)
      have hι : ContMDiff 𝓘(ℝ) radialModel ∞ ι := contMDiff_const.prodMk contMDiff_id
      have hι_d : mfderiv 𝓘(ℝ) radialModel ι 0 1 = ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) := by
        have hpm := mfderiv_prodMk (mdifferentiableAt_const (I := 𝓘(ℝ)) (I' := 𝓡 1) (c := z) (x := (0 : ℝ)))
          (mdifferentiableAt_id (I := 𝓘(ℝ)) (x := (0 : ℝ)))
        refine (congrArg (fun L => L (1 : ℝ)) hpm).trans ?_
        change (mfderiv 𝓘(ℝ) (𝓡 1) (fun _ => z) 0 1, mfderiv 𝓘(ℝ) 𝓘(ℝ) id 0 1) = _
        simp [mfderiv_id, mfderiv_const]; rfl
      refine (congrArg (mfderiv radialModel productModel F.flow (z, 0)) hι_d.symm).trans ?_
      have hcm := mfderiv_comp (0 : ℝ) (F.flow_smooth.mdifferentiableAt (by simp) (x := (z, 0)))
        (hι.mdifferentiableAt (by simp) (x := (0 : ℝ)))
      have hres := congrArg (fun L => L 1) hcm
      change mfderiv 𝓘(ℝ) productModel (fun t => F.flow (z, t)) 0 1 =
        mfderiv radialModel productModel F.flow (z, 0) (mfderiv 𝓘(ℝ) radialModel ι 0 1) at hres
      rw [← hres]
      have hγ := (curveAt_integralCurve F.Y F.hcomp (doubledRead E K z) 0).mfderiv
      have hγ1 := congrArg (fun L : ℝ →L[ℝ] Euclidean4 × ℝ => L 1) hγ
      change mfderiv 𝓘(ℝ) productModel (fun t => F.flow (z, t)) 0 1 =
        ((1 : ℝ) • F.Y (F.flow (z, 0))) at hγ1
      rw [one_smul, F.flow_zero z] at hγ1
      exact (hγ1.trans (F.Y_on_circle z)).trans (hcast _ _ (F.lift_zero z).symm (S.field z).2)
    have hlift_inj := S.initial_strip_rank F.lift z hcol1 hcol2
    rw [← hcomp_deriv (z, 0) hz0]
    exact (capInProduct_rank (F.lift (z, 0))).comp hlift_inj
  have hloc (z : Circle) := local_immersion_inj_and_rank F.flow_smooth (hrank0 z)
  choose O hOopen hzO hOinj hOrank using hloc
  have hnb (z : Circle) : ∃ V : Set Circle, IsOpen V ∧ z ∈ V ∧
      ∃ δ > 0, V ×ˢ Icc 0 δ ⊆ O z := by
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp ((hOopen z).mem_nhds (hzO z))
    obtain ⟨V₀, hV₀sub, hV₀open, hzV₀⟩ := _root_.mem_nhds_iff.mp hV
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨V₀, hV₀open, hzV₀, δ / 2, half_pos hδpos, fun u hu =>
      hVW ⟨hV₀sub hu.1, hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.2.1]; linarith [hu.2.2])⟩⟩
  choose V hVopen hzV δ hδpos hVO using hnb
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hVopen
    (fun z _ => mem_iUnion.mpr ⟨z, hzV z⟩)
  have hJne : J.Nonempty := by
    obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp (hJ (mem_univ (1 : Circle))); exact ⟨j, hj⟩
  let w : ℝ := min F.w₀ (J.inf' hJne δ)
  have hw_pos : 0 < w := lt_min F.w₀_pos ((Finset.lt_inf'_iff hJne).mpr (fun j _ => hδpos j))
  have hw_le : w ≤ F.w₀ := min_le_left _ _
  have hsub : radialDomain w ⊆ radialDomain F.w₀ := fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.trans hw_le⟩
  refine ⟨⟨w, hw_pos, F.lift, F.lift_zero, F.lift_smooth.mono hsub, ?_, ?_, ?_, ?_⟩⟩
  · intro u hu
    obtain ⟨j, hj, huj⟩ := mem_iUnion₂.mp (hJ (mem_univ u.1))
    have huO : u ∈ O j := hVO j ⟨huj, hu.2.1, hu.2.2.trans ((min_le_right _ _).trans (Finset.inf'_le δ hj))⟩
    have hmon := ((F.lift_smooth u (hsub hu)).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
      (radialDomain_uniqueMDiff hw_pos u hu) hsub
    rw [hmon]
    have hcomp := hcomp_deriv u (hsub hu)
    intro x y hxy
    apply hOrank j u huO
    rw [← hcomp]
    exact congrArg (mfderiv nativeModel productModel capInProduct (F.lift u)) hxy
  · intro z
    refine ⟨O z, hOopen z, hzO z, fun x hx y hy hxy => hOinj z hx.1 hy.1 ?_⟩
    rw [← F.capInProduct_lift (hsub hx.2), ← F.capInProduct_lift (hsub hy.2), hxy]
  · intro u hu hpos
    exact F.lift_interior (hsub hu) hpos
  · intro z hz
    refine ⟨1, zero_lt_one, ?_⟩
    have hd := (F.hasDerivAt_sideDepth z 0).hasDerivWithinAt (s := Icc 0 w)
    have hvel : sideDepthVel s F.Y (F.flow (z, 0)) = 1 := by
      have h0eq : F.flow (z, 0) = doubledRead E K z := F.flow_zero z
      rw [h0eq]
      change mfderiv productModel 𝓘(ℝ) (sideDepthProd (P := P) s) (doubledRead E K z)
        (F.Y (doubledRead E K z)) = 1
      rw [F.Y_on_circle z]
      exact (sideDepthProd_deriv_capInProduct (P := P) (U := U) s
        (diskBoundaryRead E K z) (S.field z).2).trans (S.inward z hz)
    rw [hvel] at hd
    exact hd.congr (fun t ht => by
      rw [← sideDepthProd_capInProduct s, F.capInProduct_lift (hsub ⟨mem_univ _, ht⟩)])
      (by rw [← sideDepthProd_capInProduct s, F.capInProduct_lift (hsub ⟨mem_univ _, le_rfl, hw_pos.le⟩)])

/-! ## Unconditional corollaries discharging L2 everywhere in the I3 chain -/

/-- Unconditional smooth embedded attaching annulus for every prepared original circle. -/
theorem original_marked_annulus_unconditional : Nonempty (OriginalMarkedAnnulus E K) := by
  obtain ⟨S⟩ := markedStripGermLeaf_holds T E K
  obtain ⟨M, _, _⟩ := S.original_annulus_exact
  exact ⟨M⟩

/-- Unconditional collared continuous disk for every controlled side homotopy. -/
theorem collaredDisk_unconditional (s : Side) {p q : W U} (γ δ : Path p q) (Δ : γ.Homotopy δ)
    (hγ : ∀ t, γ t ∈ X ∩ band R m b) (hδ : ∀ t, δ t ∈ sideSet U s ∩ band R m b)
    (hΔ : ∀ z, Δ z ∈ band R m b) :
    Nonempty (CollaredDisk R m b X N s γ δ Δ) :=
  collaredDisk_of_markedStripGerm markedStripGermLeaf_holds s γ δ Δ hγ hδ hΔ

/-- Riskiest leaf L3 reduced unconditionally to L3b (interior embedding) + L3c (transversality). -/
theorem embeddedTransverseDiskFamily_of_L3b_L3c (R : OriginalRealization U)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R)
    (hL3c : DiskFrontierTransversalityLeaf R) :
    EmbeddedTransverseDiskFamilyLeaf R :=
  embeddedTransverseDiskFamily_of_split R markedStripGermLeaf_holds hL3b hL3c

/-- `i3GeometryW R` with Leaf L2 unconditionally eliminated. -/
theorem i3GeometryW_of_leaves_L2_proved (R : OriginalRealization U)
    (hL1 : FiniteRelPi1GenLeaf R)
    (hL3b : RelativeDiskInteriorEmbeddingLeaf R) (hL3c : DiskFrontierTransversalityLeaf R)
    (hL4 : InnermostSubdiskSiteLeaf R) (hL5 : TwoHandleInv2PreservationLeaf U)
    (hL6 : TwoHandleRelPi1TransportLeaf U) :
    i3GeometryW R :=
  i3GeometryW_of_split_leaves R hL1 markedStripGermLeaf_holds hL3b hL3c hL4 hL5 hL6

end Poincare4D.H1.Handle.I3A
