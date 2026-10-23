import ConcaveCoverageTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualConcaveCollarCoverage
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open ActualFiniteConcaveCollarPS LocalPlumbingInwardCollar
open scoped ContDiff

/-- Both angular charts can be centered at the original recovered phases. -/
theorem phase_center (z : LocalPlumbingBoundary.Phase) :
    ∃ c : ℝ, phaseWindow c zeroAngle = z := by
  obtain ⟨c,hc⟩ := Circle.exp_surjective (phaseCircleHomeomorph z)
  refine ⟨c,?_⟩
  apply phaseCircleHomeomorph.injective
  change Circle.exp (c+(zeroAngle:ℝ)) = _
  simpa only [zeroAngle,add_zero] using hc

theorem inverse_in_open_interval (negative : Bool) (q : LocalPatch negative)
    (hw : q ∈ LocalPlumbingBoundary.localWindow negative) (hi : q ∈ localImage negative) :
    (localInverse negative ⟨q,hi⟩).2.1.val ∈ Ioo (-normalRadius) normalRadius := by
  let s := localInverse negative ⟨q,hi⟩
  have he : localCollar negative s = q := localCollar_localInverse negative ⟨q,hi⟩
  have hnorms := hw
  rw [← he] at hnorms
  change ‖(KinkyPlumbing.closedRealization negative _ _).1‖ < portRadius ∧
    ‖(KinkyPlumbing.closedRealization negative _ _).2‖ < portRadius at hnorms
  rw [realization_localCollar,norm_collarMap_first,norm_collarMap_second] at hnorms
  have hR : portRadius = 2*normalRadius := by norm_num
  rw [hR,first_lt_upper (by norm_num : 0<normalRadius) s.1.property.1,
    second_lt_upper (by norm_num : 0<normalRadius) s.1.property.1] at hnorms
  exact ⟨hnorms.2,hnorms.1⟩

/-- All original nonzero local points away from ports are covered, with the
canonical radial inverse and angular centers; no chart witness is supplied. -/
theorem centered_reconstruction (negative : Bool) (q : LocalPatch negative)
    (hw : q ∈ LocalPlumbingBoundary.localWindow negative) (hi : q ∈ localImage negative) :
    ∃ (c d : ℝ) (p : domain), localCollar negative (parameters c d p) = q ∧
      p.val.2 = (0,0) ∧
      p.val.1.val.2 = inverseTime normalRadius
        (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q) ∧
      p.val.1.val.1 = inverseSigma normalRadius
        (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) q) := by
  let s := localInverse negative ⟨q,hi⟩
  obtain ⟨c,hc⟩ := phase_center s.2.2.1
  obtain ⟨d,hd⟩ := phase_center s.2.2.2
  let p : domain := pack (s.1,⟨s.2.1.val,inverse_in_open_interval negative q hw hi⟩,
    zeroAngle,zeroAngle)
  have hp : parameters c d p = s := by
    change (s.1, (⟨s.2.1.val,_⟩ : Icc (-normalRadius) normalRadius),
      phaseWindow c zeroAngle, phaseWindow d zeroAngle) = s
    rw [hc,hd]
  refine ⟨c,d,p,?_,rfl,rfl,rfl⟩
  rw [hp]
  exact localCollar_localInverse negative ⟨q,hi⟩

theorem chart_image_exact (negative : Bool) (q : LocalPatch negative) :
    (∃ (c d : ℝ) (p : domain), localCollar negative (parameters c d p) = q) ↔
      q ∈ LocalPlumbingBoundary.localWindow negative ∧ q ∈ localImage negative := by
  constructor
  · rintro ⟨c,d,p,rfl⟩
    refine ⟨local_mem_window negative c d p,?_⟩
    exact (localCollarHomeomorph negative (parameters c d p)).property
  · rintro ⟨hw,hi⟩
    obtain ⟨c,d,p,hp,_⟩ := centered_reconstruction negative q hw hi
    exact ⟨c,d,p,hp⟩

theorem boundary_mem_localImage (negative : Bool) (q : LocalPatch negative)
    (hq : q ∈ GlobalPlumbingBoundaryDefs.localBoundary negative) : q ∈ localImage negative := by
  apply (localImage_iff_nonzero negative q).mpr
  have h := (LocalPlumbingBoundary.localBoundary_iff_norms_ge negative q).mp hq
  have hr : 0 < normalRadius := by norm_num
  exact ⟨norm_pos_iff.mp (hr.trans_le h.1),norm_pos_iff.mp (hr.trans_le h.2)⟩

theorem complete_local_boundary_cover (n : ℕ) (sign : Fin n → Bool) (k : Fin n)
    (q : LocalPatch (sign k))
    (hq : FiniteKinkPlumbing.localInclusion sign k q ∈ FiniteKinkBoundary.boundarySet sign) :
    (∃ (c d : ℝ) (p : domain),
      chart sign k c d p = FiniteKinkPlumbing.localInclusion sign k q ∧
      p.val.1.val.2 = 0 ∧ p.val.2 = (0,0) ∧
      IsOpenEmbedding (chart sign k c d) ∧
      (∀ (b : Bool), ContDiff ℝ ∞ (extension c d b) ∧
        ∀ u : domain, onPiece b (raw u.val) →
          extension c d b (raw u.val) = physical c d (raw u.val) ∧
          Function.Injective (fderiv ℝ (extension c d b) (raw u.val)))) ∨
    (∃ (b : Bool) (a : Torus), ‖(a.2 : Plane)‖ = normalRadius ∧
      GlobalSelfPlumbing.localPorts (sign k) (b,a) = q) := by
  have hb := (FiniteKinkBoundary.localInclusion_mem_iff sign k q).mp hq
  rcases CompactPlumbingAtlas.localBoundary_region_or_port (sign k) q hb with hw | hp
  · obtain ⟨c,d,p,hp,hzero,_⟩ := centered_reconstruction (sign k) q hw
      (boundary_mem_localImage (sign k) q hb)
    have he : chart sign k c d p = FiniteKinkPlumbing.localInclusion sign k q :=
      congrArg (FiniteKinkPlumbing.localInclusion sign k) hp
    refine Or.inl ⟨c,d,p,he,?_,hzero,isOpenEmbedding_chart sign k c d,?_⟩
    · exact (chart_boundary_iff sign k c d p).mp (he.symm ▸ hq)
    · intro b
      exact ⟨extension_contDiff c d b,fun u hu =>
        ⟨extension_agrees c d b (raw u.val) hu,extension_derivative_injective c d b u hu⟩⟩
  · exact Or.inr hp

/-- Exhaustive original local boundary coverage, with regular chart data and
literal closed-port parameters. No assertion about the remaining outside atlas. -/
theorem concaveCoverageTarget_holds : concaveCoverageTarget :=
  ⟨chart_image_exact,centered_reconstruction,complete_local_boundary_cover⟩

end Poincare4D.ActualConcaveCollarCoverage
