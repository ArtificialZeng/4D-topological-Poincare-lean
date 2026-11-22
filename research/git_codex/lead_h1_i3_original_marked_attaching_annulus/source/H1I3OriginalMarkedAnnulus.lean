import H1I3MarkedStripCompact

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar I3DiskSource
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  (E : FullLowerEmbedding D) (K : FullUpperEmbedding T)

theorem unpolarLift_polar (z : puncturedComplex) : unpolarLift (polar z) = z := by
  apply Subtype.ext
  rw [unpolarLift_coe (by change 1-punctureNorm z < 1; linarith [punctureNorm_pos z]),
    unpolar_polar]

theorem unpolarLift_at_polar (z : puncturedComplex) :
    MDifferentiableAt radialModel 𝓘(ℝ,ℂ) unpolarLift (polar z) := by
  have ho : IsOpen {u : Circle × ℝ | u.2 < 1} := isOpen_lt continuous_snd continuous_const
  have hz : polar z ∈ {u : Circle × ℝ | u.2 < 1} := by
    change 1-punctureNorm z < 1
    linarith [punctureNorm_pos z]
  exact ((unpolarLift_smooth.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))

theorem unpolarLift_derivative_surjective (z : puncturedComplex) :
    Surjective (mfderiv radialModel 𝓘(ℝ,ℂ) unpolarLift (polar z)) := by
  have he : unpolarLift ∘ polar = id := funext unpolarLift_polar
  have hc := mfderiv_comp z (unpolarLift_at_polar z)
    (polar_smooth.mdifferentiableAt (by simp))
  rw [he,mfderiv_id] at hc
  exact (show RightInverse (mfderiv 𝓘(ℝ,ℂ) radialModel polar z)
    (mfderiv radialModel 𝓘(ℝ,ℂ) unpolarLift (polar z)) from
    fun v => (congrArg (fun f => f v) hc).symm).surjective

theorem shell_rank_of_strip (S : MarkedStripGerm E K) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hrw : 1-r ≤ S.width) (z : puncturedComplex) (hz : z ∈ puncturedShell r) :
    Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel (S.read ∘ polar) (puncturedShell r) z) := by
  let Q := radialDomain (1-r)
  let F := S.read ∘ polar
  let u := polar z
  have hu : u ∈ Q := polar_maps_shell hz
  have hs : Q ⊆ radialDomain S.width := fun _ h => ⟨h.1,h.2.1,h.2.2.trans hrw⟩
  have hU := radialDomain_uniqueMDiff (sub_pos.mpr hr₁) u hu
  have hS := (S.smooth u (hs hu)).mdifferentiableWithinAt (by simp)
  have hRank : Injective (mfderivWithin radialModel nativeModel S.read Q u) := by
    rw [hS.mfderivWithin_mono hU hs]
    exact S.rank u (hs hu)
  have hFu : MDifferentiableWithinAt 𝓘(ℝ,ℂ) nativeModel F (puncturedShell r) (unpolarLift u) := by
    rw [show unpolarLift u = z from unpolarLift_polar z]
    exact ((S.smooth.mono hs).comp polar_smooth.contMDiffOn polar_maps_shell z hz)
      |>.mdifferentiableWithinAt (by simp)
  have hLu := unpolarLift_at_polar z
  have hc := mfderivWithin_comp u hFu hLu.mdifferentiableWithinAt
    (unpolarLift_maps_strip hr) hU
  have hEq : EqOn (F ∘ unpolarLift) S.read Q := by
    intro x hx
    change S.read (polar (unpolarLift x)) = S.read x
    rw [polar_unpolarLift (by have := hx.2.2; linarith)]
  have he := (hS.mono hs).mfderivWithin_congr_mono hEq (hEq hu) hU (subset_refl Q)
  have hComp : Injective (mfderivWithin radialModel nativeModel (F ∘ unpolarLift) Q u) := by
    rw [he]
    exact hRank
  rw [hc,mfderivWithin_eq_mfderiv hU hLu] at hComp
  intro x y hxy
  obtain ⟨v,hv⟩ := unpolarLift_derivative_surjective z x
  obtain ⟨w,hw⟩ := unpolarLift_derivative_surjective z y
  let flowDerivative : TangentSpace radialModel u → ℂ :=
    mfderiv radialModel 𝓘(ℝ,ℂ) unpolarLift u
  let injectiveComposite (w : puncturedComplex) : Prop :=
    Injective (fun a => (mfderivWithin 𝓘(ℝ,ℂ) nativeModel F (puncturedShell r) w)
      (flowDerivative a))
  have hAtU : injectiveComposite (unpolarLift u) := hComp
  have hAtZ : injectiveComposite z := unpolarLift_polar z ▸ hAtU
  have heq : v = w := hAtZ (by
    change (mfderivWithin 𝓘(ℝ,ℂ) nativeModel F (puncturedShell r) z)
        ((mfderiv radialModel 𝓘(ℝ,ℂ) unpolarLift (polar z)) v) =
      (mfderivWithin 𝓘(ℝ,ℂ) nativeModel F (puncturedShell r) z)
        ((mfderiv radialModel 𝓘(ℝ,ℂ) unpolarLift (polar z)) w)
    exact (congrArg _ hv).trans (hxy.trans (congrArg _ hw.symm)))

  exact hv.symm.trans (heq ▸ hw)

/-- An annulus in the original complex source. Rank is measured in that
source, including both closed radial walls. -/
structure OriginalMarkedAnnulus where
  r : ℝ
  r_pos : 0 < r
  r_lt_one : r < 1
  collar : C(CollarAnnulus r,W U)
  embedding : IsEmbedding collar
  read : puncturedComplex → W U
  restrict_read : ∀ z, collar z = read (annulusPuncture r_pos z)
  smooth : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ read (puncturedShell r)
  rank : ∀ z ∈ puncturedShell r, Injective
    (mfderivWithin 𝓘(ℝ,ℂ) nativeModel read (puncturedShell r) z)
  band : ∀ z, collar z ∈ H1.band R m b
  interior : ∀ z : CollarAnnulus r, ‖(z:ℂ)‖ < 1 → collar z ∈ interiorStratum U
  boundary : ∀ z, collar (boundaryInAnnulus r_lt_one.le z) = diskBoundaryRead E K z
  inward : ∀ z : Circle, diskBoundaryRead E K z ∈ sideSet U s → ∃ a > 0,
    HasDerivWithinAt (fun t => sideDepth U s (read (unpolarLift (z,t))))
      a (Icc 0 (1-r)) 0

theorem collarAnnulus_isCompact (r : ℝ) : IsCompact {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    simpa [Metric.mem_closedBall,dist_zero_right] using hz.2

theorem MarkedStripGerm.original_annulus_exact (S : MarkedStripGerm E K) :
    ∃ M : OriginalMarkedAnnulus E K, 1-M.r ≤ S.width ∧
      ∀ z, M.collar z = S.read (polar (annulusPuncture M.r_pos z)) := by
  obtain ⟨ρ,hρ,hρ₁,hρw,hInj,hBand⟩ := S.thin E K
  let r := 1-ρ
  have hr : 0 < r := sub_pos.mpr hρ₁
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have he : 1-r = ρ := sub_sub_cancel 1 ρ
  have hSub : radialDomain (1-r) ⊆ radialDomain S.width :=
    fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans (he ▸ hρw)⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (S.read ∘ polar) (puncturedShell r) :=
    (S.smooth.mono hSub).comp polar_smooth.contMDiffOn polar_maps_shell
  have hp (z : CollarAnnulus r) : annulusPuncture hr z ∈ puncturedShell r := z.property
  have ha : Continuous (annulusPuncture hr) := continuous_subtype_val.subtype_mk _
  let A₀ : C(CollarAnnulus r,W U) :=
    ⟨(S.read ∘ polar) ∘ annulusPuncture hr,hSmooth.continuousOn.comp_continuous ha hp⟩
  let _ : CompactSpace (CollarAnnulus r) := isCompact_iff_compactSpace.mp (collarAnnulus_isCompact r)
  have hPol (z : CollarAnnulus r) : polar (annulusPuncture hr z) ∈ radialDomain ρ :=
    he ▸ polar_maps_shell (hp z)
  have hA₀ : IsEmbedding A₀ := by
    apply (Continuous.isClosedEmbedding A₀.continuous _).isEmbedding
    intro z w h
    have hx := hInj (hPol z) (hPol w) h
    apply Subtype.ext
    exact (unpolar_polar (annulusPuncture hr z)).symm.trans
      ((congrArg unpolar hx).trans (unpolar_polar (annulusPuncture hr w)))
  refine ⟨⟨r,hr,hr₁,A₀,hA₀,S.read ∘ polar,fun _ => rfl,hSmooth,
    shell_rank_of_strip E K S hr hr₁ (he ▸ hρw),?_,?_,?_,?_⟩,he ▸ hρw,fun _ => rfl⟩
  · intro z
    exact hBand (hPol z)
  · intro z hz
    exact S.interior _ (hSub (polar_maps_shell (hp z))) (sub_pos.mpr hz)
  · intro z
    change S.read (polar (annulusPuncture hr (boundaryInAnnulus hr₁.le z))) = _
    rw [polar_boundary,S.boundary]
  · intro z hz
    obtain ⟨a,ha,hd⟩ := S.inward z hz
    have hs : Icc 0 (1-r) ⊆ Icc 0 S.width :=
      Icc_subset_Icc_right (he ▸ hρw)
    refine ⟨a,ha,(hd.mono hs).congr_of_mem ?_ ⟨le_rfl,sub_nonneg.mpr hr₁.le⟩⟩
    intro t ht
    change sideDepth U s (S.read (polar (unpolarLift (z,t)))) = _
    rw [polar_unpolarLift (by change t < 1; linarith [ht.2])]

theorem MarkedStripGerm.original_annulus (S : MarkedStripGerm E K) :
    Nonempty (OriginalMarkedAnnulus E K) :=
  ⟨(S.original_annulus_exact E K).choose⟩

theorem OriginalMarkedAnnulus.compact_image (M : OriginalMarkedAnnulus E K) :
    IsCompact (range M.collar) := by
  let _ : CompactSpace (CollarAnnulus M.r) :=
    isCompact_iff_compactSpace.mp (collarAnnulus_isCompact M.r)
  exact isCompact_range M.collar.continuous

theorem OriginalMarkedAnnulus.lower_read (M : OriginalMarkedAnnulus E K) (t : I) :
    M.collar (lowerOnAnnulus M.r_lt_one.le t) = longitudePath E.improved.lower t := by
  have h : lowerOnAnnulus M.r_lt_one.le t =
      boundaryInAnnulus M.r_lt_one.le (diskLowerSource t) :=
    Subtype.ext (diskLowerSource_exact t).symm
  rw [h,M.boundary,diskBoundaryRead_lower]

theorem OriginalMarkedAnnulus.upper_read (M : OriginalMarkedAnnulus E K) (t : I) :
    M.collar (upperOnAnnulus M.r_lt_one.le t) = longitudePath K.upper t := by
  have h : upperOnAnnulus M.r_lt_one.le t =
      boundaryInAnnulus M.r_lt_one.le (diskUpperSource t) :=
    Subtype.ext (diskUpperSource_exact t).symm
  rw [h,M.boundary,diskBoundaryRead_upper]

theorem OriginalMarkedAnnulus.on_side (M : OriginalMarkedAnnulus E K) :
    range M.collar ∩ sideSet U s = range K.upper := by
  rw [← diskBoundaryRead_on_side E K]
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have h : ‖(z:ℂ)‖ = 1 := eq_of_le_of_not_lt z.property.2 fun h =>
      (Set.disjoint_left.mp (interiorStratum_disjoint_side s)) (M.interior z h) hz
    let w : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr h⟩
    have hw : boundaryInAnnulus M.r_lt_one.le w = z := Subtype.ext rfl
    exact ⟨⟨w,(M.boundary w).symm.trans (congrArg M.collar hw)⟩,hz⟩
  · rintro ⟨⟨w,rfl⟩,hw⟩
    exact ⟨⟨_,M.boundary w⟩,hw⟩

end Poincare4D.H1.Handle.I3AttachingAnnulus
