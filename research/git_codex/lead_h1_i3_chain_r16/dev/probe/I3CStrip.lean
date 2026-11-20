import I3CFlowRank
import I3CCapLift
import I3CAdmitted

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3AttachingAnnulus I3RelativeNormal I3MarkedAmbient
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
  {S : OriginalMarkedNormalField E K}

theorem DoubleFlowRead.height_derivative (F : DoubleFlowRead S) (z : Circle) :
    HasDerivAt (fun t => (F.read (z,t)).2)
      (mfderiv nativeModel 𝓘(ℝ) (haHeight U) (diskBoundaryRead E K z) (S.field z).2) 0 := by
  let g : ℝ → P × ℝ := fun t => F.read (z,t)
  have hg : ContMDiff 𝓘(ℝ) productModel ∞ g :=
    F.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hs : ContMDiff productModel 𝓘(ℝ) ∞ (Prod.snd : P × ℝ → ℝ) := contMDiff_snd
  have hD := ((hs.mdifferentiableAt (by simp) (x := g 0)).hasMFDerivAt).comp (0:ℝ)
    (hg.mdifferentiableAt (by simp) (x := (0:ℝ))).hasMFDerivAt
  have hF := hasMFDerivAt_iff_hasFDerivAt.mp hD
  have hRate : ((mfderiv productModel 𝓘(ℝ) Prod.snd (g 0)).comp
      (mfderiv 𝓘(ℝ) productModel g 0)) 1 =
      mfderiv nativeModel 𝓘(ℝ) (haHeight U) (diskBoundaryRead E K z) (S.field z).2 := by
    rw [mfderiv_snd]
    change (mfderiv 𝓘(ℝ) productModel g 0 1).2 = _
    exact (congrArg Prod.snd (F.velocity z)).trans (height_column _ _)
  let d : ℝ →L[ℝ] ℝ := (mfderiv productModel 𝓘(ℝ) Prod.snd (g 0)).comp
    (mfderiv 𝓘(ℝ) productModel g 0)
  have hF' : HasFDerivAt (fun t => (F.read (z,t)).2) d 0 := hF
  have hRate' : d 1 = mfderiv nativeModel 𝓘(ℝ) (haHeight U)
      (diskBoundaryRead E K z) (S.field z).2 := hRate
  exact hRate' ▸ hF'.hasDerivAt

private def sideDepthScalar (s : Side) (t : ℝ) : ℝ :=
  match s with
  | .bottom => t
  | .top => 1 - t

private theorem sideDepth_eq_scalar (s₀ : Side) (w : W U) :
    sideDepth U s₀ w = sideDepthScalar s₀ (haHeight U w) := by
  cases s₀ <;> rfl

theorem DoubleFlowRead.inward_jet (F : DoubleFlowRead S) (z : Circle)
    (hz : diskBoundaryRead E K z ∈ sideSet U s) :
    HasDerivAt (fun t => sideDepthScalar s (F.read (z,t)).2) 1 0 := by
  cases s with
  | bottom =>
    have h := F.height_derivative z
    have he := S.inward z hz
    change mfderiv nativeModel 𝓘(ℝ) (haHeight U) (diskBoundaryRead E K z) (S.field z).2 = 1 at he
    exact he ▸ h
  | top =>
    have h := (F.height_derivative z).const_sub 1
    have he := (topDepth_derivative (diskBoundaryRead E K z) (S.field z).2).symm.trans (S.inward z hz)
    exact he ▸ h

/-- The global product flow restricts to a genuine one-sided strip in the literal cap. -/
theorem DoubleFlowRead.markedStrip (F : DoubleFlowRead S) : Nonempty (MarkedStripGerm E K) := by
  obtain ⟨ε, hε, hRank⟩ := F.rank_near_circle
  let z₀ : Circle := 1
  let g := liftToCap (diskBoundaryRead E K z₀) ∘ F.read
  have hImage : MapsTo F.read (radialDomain ε) (range (capInProduct (U := U))) := by
    intro x hx
    rcases lt_or_eq_of_le hx.2.1 with hp | h0
    · exact interior_in_range_cap (F.enters x.1 x.2 ⟨hp, hx.2.2.trans hε.2⟩)
    · have he : x = (x.1,0) := Prod.ext rfl h0.symm
      rw [he, F.initial]
      exact mem_range_self _
  have hCap : ∀ x ∈ radialDomain ε, capInProduct (g x) = F.read x :=
    fun x hx => capInProduct_liftToCap _ (hImage hx)
  have hSmooth : ContMDiffOn radialModel nativeModel ∞ g (radialDomain ε) :=
    liftToCap_smoothOn _ F.smooth.contMDiffOn hImage
  have hZero (z : Circle) : (z,0) ∈ radialDomain ε := ⟨mem_univ _, le_rfl, hε.1.le⟩
  have hBoundary (z : Circle) : g (z,0) = diskBoundaryRead E K z :=
    capInProduct_embedding.injective ((hCap _ (hZero z)).trans (F.initial z))
  refine ⟨⟨ε, hε.1, g, hBoundary, hSmooth, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hU := radialDomain_uniqueMDiff hε.1 x hx
    have hDiff := (hSmooth x hx).mdifferentiableWithinAt (by simp)
    have hD := mfderiv_comp_mfderivWithin x
      (capInProduct_smooth.mdifferentiableAt (by simp) (x := g x)) hDiff hU
    have he : mfderivWithin radialModel productModel (capInProduct ∘ g) (radialDomain ε) x =
        mfderivWithin radialModel productModel F.read (radialDomain ε) x :=
      mfderivWithin_congr_of_mem hCap hx
    rw [he, mfderivWithin_eq_mfderiv hU (F.smooth.mdifferentiableAt (by simp) (x := x))] at hD
    intro u v h
    apply hRank x hx
    rw [hD]
    exact congrArg (mfderiv nativeModel productModel capInProduct (g x)) h
  · intro z
    obtain ⟨O, ho, hz, hInj⟩ := F.locally_inj_at_zero z
    refine ⟨O, ho, hz, ?_⟩
    intro x hx y hy he
    exact hInj hx.1 hy.1 ((hCap x hx.2).symm.trans ((congrArg capInProduct he).trans (hCap y hy.2)))
  · intro x hx hpos
    have hh := F.enters x.1 x.2 ⟨hpos, hx.2.2.trans hε.2⟩
    have he : haHeight U (g x) = (F.read x).2 := congrArg Prod.snd (hCap x hx)
    rw [← he] at hh
    exact interiorStratum_of_depth hh.1 hh.2
  · intro z hz
    refine ⟨1, by norm_num, ?_⟩
    have hDer := (F.inward_jet z hz).hasDerivWithinAt (s := Icc 0 ε)
    have hEq : ∀ t ∈ Icc (0:ℝ) ε, sideDepth U s (g (z,t)) =
        sideDepthScalar s (F.read (z,t)).2 := by
      intro t ht
      have he : haHeight U (g (z,t)) = (F.read (z,t)).2 :=
        congrArg Prod.snd (hCap _ ⟨mem_univ _, ht⟩)
      exact (sideDepth_eq_scalar s (g (z,t))).trans (congrArg (sideDepthScalar s) he)
    exact hDer.congr hEq (hEq 0 ⟨le_rfl, hε.1.le⟩)

theorem markedStripLeaf_holds : MarkedStripLeaf U := by
  intro R m b X N s p q L A T D E K
  obtain ⟨S⟩ := original_marked_normal_field E K
  obtain ⟨F⟩ := doubleFlowRead_of_marked_field S
  exact F.markedStrip

theorem markedAnnulusLeaf_holds : MarkedAnnulusLeaf U :=
  markedAnnulus_of_strip markedStripLeaf_holds

theorem i3GeometryW_of_remaining_leaves (R : OriginalRealization U)
    (hFinite : FinitePresentationLeaf R) (hMarked : MarkedRelativeGeneralPosition U)
    (hInterior : AdmittedInteriorGeneralPosition U)
    (hRoute : AdmittedExchangeRoutingLeaf R) (hEffect : InteriorTwoBatchEffectLeaf U) :
    i3GeometryW R :=
  i3GeometryW_of_admitted_leaves R hFinite markedAnnulusLeaf_holds hMarked hInterior hRoute hEffect

end Poincare4D.H1.Handle.I3C
