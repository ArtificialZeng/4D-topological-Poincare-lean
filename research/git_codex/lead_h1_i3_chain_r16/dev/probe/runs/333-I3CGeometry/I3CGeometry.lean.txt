import I3CStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
open I3UpperSide I3AttachingCircle I3AttachingAnnulus I3RelativeNormal I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem markedAnnulus_of_strip (h : MarkedStripLeaf U) : MarkedAnnulusLeaf U := by
  intro R m b X N s p q L A T D E K
  obtain ⟨S⟩ := h E K
  exact S.original_annulus E K

/-- Use the proved relative filling on the literal marked collar before invoking
general position. The remaining problem is smoothing and perturbing an admitted disk. -/
theorem markedSurface_of_relativeGeneralPosition
    (h : MarkedRelativeGeneralPosition U) : MarkedSurfaceLeaf U := by
  intro R m b X N s p q L A T D E K p₀ q₀ γ δ Δ left right η he hη hl hr hΔ M hM
  subst A
  obtain ⟨v, hv, hv₁, F, hF, hShell, _⟩ :=
    M.fill_original_marked_disk Δ left right η T E K hη hl hr hΔ
  obtain ⟨w, hw, _, hw₁, hW⟩ := h M hM v hv hv₁ F hF hShell
  exact ⟨w, hw, hw₁, hW⟩

/-- Derive the signed site fields from a smooth disk agreeing near the attaching sphere. -/
theorem interiorSite_of_disk_data {O X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (Q : InteriorDiskRequest O X N mode) (f : Disk 2 → W U)
    (hf : ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f) (hInj : InjOn f (closedBall 0 1))
    (hRank : ∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel f x))
    (hInner : MapsTo f (closedBall 0 Q.r) (O ∩ interiorStratum U ∩ coreSide X mode))
    (hShell : ∀ x, Q.r < ‖x‖ → f x = Q.seed x) :
    ∃ S : HandleSiteR2 X N mode, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      ∀ x : Disk 2, Q.r < ‖x‖ → S.core (cast (congrArg Disk hk.symm) x) = Q.seed x := by
  have hSub {x : Disk 2} (hx : x ∈ closedBall (0 : Disk 2) 1) :
      f x ∈ O ∩ interiorStratum U := by
    by_cases h : Q.r < ‖x‖
    · rw [hShell x h]
      exact ⟨Q.band hx, Q.stratum hx⟩
    · exact (hInner (by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h)).1
  have hAtt : MapsTo f (sphere (0 : Disk 2) 1) (frontier X) := by
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    rw [hShell x (hx' ▸ Q.r_lt_one)]
    exact Q.attaching hx
  have hSide : MapsTo f (ball (0 : Disk 2) 1) (coreSide X mode) := by
    intro x hx
    by_cases h : Q.r < ‖x‖
    · rw [hShell x h]
      exact Q.side hx
    · exact (hInner (by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h)).2
  have hTrans : ∀ x ∈ sphere (0 : Disk 2) 1, Transverse mode (N.ρ ∘ f) x := by
    intro x hx
    have hx' : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have ho : IsOpen {y : Disk 2 | Q.r < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hxO : x ∈ {y : Disk 2 | Q.r < ‖y‖} := by
      change Q.r < ‖x‖
      rw [hx']
      exact Q.r_lt_one
    have hev : N.ρ ∘ f =ᶠ[𝓝 x] N.ρ ∘ Q.seed := by
      filter_upwards [ho.mem_nhds hxO] with y hy
      exact congrArg N.ρ (hShell y hy)
    have hd := hev.fderiv_eq (𝕜 := ℝ)
    have hs := Q.collar_sign x hx
    cases mode <;> simp only [Transverse] at hs ⊢ <;> rwa [hd]
  have hDiff : coreDom .interior 2 \ attachArc .interior 2 = ball (0 : Disk 2) 1 := by
    ext x
    simp only [coreDom, attachArc, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere,
      Metric.mem_ball, dist_zero_right]
    exact lt_iff_le_and_ne.symm
  let S : HandleSiteR2 X N mode :=
    { k := 2
      one_le := by decide
      le_two := le_rfl
      placement := .interior
      core := f
      smooth := hf
      injOn := hInj
      immersion := hRank
      in_stratum := fun _ ⟨x, hx, he⟩ => he ▸ (hSub hx).2
      attaching := hAtt.image_subset
      side := by
        change f '' (coreDom .interior 2 \ attachArc .interior 2) ⊆ coreSide X mode
        rw [hDiff]
        exact hSide.image_subset
      transverse := hTrans
      face_transverse := trivial }
  refine ⟨S, rfl, rfl, ?_, hShell⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hSub hx).1

theorem interiorSite_of_generalPosition
    (h : InteriorDiskGeneralPosition U) : InteriorSiteLeaf U := by
  intro O X N mode Q
  obtain ⟨f, hf, hInj, hRank, hInner, hShell⟩ := h Q
  exact interiorSite_of_disk_data Q f hf hInj hRank hInner hShell

end Poincare4D.H1.Handle.I3C
