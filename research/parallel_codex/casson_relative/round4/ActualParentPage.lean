import ActualLocalPage

/-! Immediate consumer: compression by the already checked ORIGINAL-radius
child caps, then the still-unproved full solid-torus pair homeomorphism.
The narrow page is pulled back on the same boundary; no smaller Filled model
is used and no interior child disks are relabeled as boundary caps. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualParentPage
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicFamily Round4ActualOutsidePage Round4ActualLocalPage
open Round4ActualOutsideCorrection (Strip)

private theorem real_family_in_page {d : ℝ} (hdw : d < width)
    (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a)
    (hs : ∀ p : Strip d, ∃ hz : BoundaryPeriodicOutside.gamma p.1 p.2 ∈ outsideBase,
      f ⟨BoundaryPeriodicOutside.gamma p.1 p.2,hz⟩ =
        Circle.exp (normalAngle negative p.1 p.2 0))
    (u : Icc (-d) d) (θ : loopCircle) :
    periodicFamily negative (θ,(⟨(u:ℝ),abs_lt.mp ((abs_le.mpr u.property).trans_lt hdw)⟩,0)) ∈
      range (pageEmbedding negative f hf) := by
  let q : Transverse := (⟨(u:ℝ),abs_lt.mp ((abs_le.mpr u.property).trans_lt hdw)⟩,0)
  have hl (s : I) : localFamily negative (s,q) ∈ range (localPage negative) := by
    obtain ⟨p,hp⟩ := local_real_strip negative s (localTransverse q).1
    exact ⟨p,hp⟩
  have hg (s : I) : outsideFamily negative (s,q) ∈ range (outsideGraph negative f) := by
    obtain ⟨hz,he⟩ := hs (s,u)
    refine ⟨⟨BoundaryPeriodicOutside.gamma s u,hz⟩,?_⟩
    apply Subtype.ext
    apply congrArg (outsideInclusion negative)
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    change normalRadius • (f ⟨BoundaryPeriodicOutside.gamma s u,hz⟩:Plane) =
      normalRadius • (Circle.exp (normalAngle negative s u 0):Plane)
    rw [he]
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [periodicFamily_interval,range_pageEmbedding]
  let F := localFamily negative
  let G := outsideFamily negative
  let h0 := faces_zero negative
  let h1 := faces_one negative
  have hrange : range (ParametricCirclePasting.closedPath F G h0 h1 q) =
      range (ParametricCirclePasting.slice F q) ∪ range (ParametricCirclePasting.slice G q) := by
    simp only [ParametricCirclePasting.closedPath,Path.trans_range,
      ParametricCirclePasting.returnPath,Path.cast_coe,Path.symm_range]
  have hm := mem_range_self (f:=ParametricCirclePasting.closedPath F G h0 h1 q) t
  rw [hrange] at hm
  rcases hm with ⟨s,he⟩ | ⟨s,he⟩
  · exact Or.inl (he ▸ hl s)
  · exact Or.inr (he ▸ hg s)

/-- A global embedded pants-plus-annulus quotient in the SAME actual parent
boundary, containing the WHOLE real-diameter annulus of the original finite
tube. Its actual supported shrink and the complete port equations are all
consumed here. Exact tube intersection, local flatness, the outer radial
annulus to the core, and compression to a disk remain subsequent obligations. -/
theorem exists_actual_parent_page (sign : Fin 1 → Bool) :
    ∃ E : C(PageDomain (sign 0),BoundarySpace (sign 0)),
      IsClosedEmbedding E ∧
      (∀ (θ : loopCircle)
          (u : Icc (-FiniteSingleCancellation.tubeRadius sign)
            (FiniteSingleCancellation.tubeRadius sign)),
        ExplicitPeriodicTube.diskMap (sign 0)
          ((ExplicitFiniteGeneratorTubes.radius_lt sign 0).trans
            (ExplicitProtectedTube.radius_lt_width (sign 0)))
          (θ,⟨((u:ℝ):Plane),by
            rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
            exact abs_le.mpr u.property⟩) ∈ range E) := by
  let r := FiniteSingleCancellation.tubeRadius sign
  have hr : 0 < r := FiniteSingleCancellation.tubeRadius_pos sign
  have hrR : r < ExplicitProtectedTube.radius (sign 0) :=
    ExplicitFiniteGeneratorTubes.radius_lt sign 0
  obtain ⟨d,f,hd,hdr,hdw,_,hf,hs⟩ := exists_actual_outside_page (sign 0) hr
  have hf' : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase (sign 0) a := by
    intro b a
    have h := hf b (basePoint a)
    rw [phase_basePoint] at h
    exact h
  obtain ⟨H,hH,_⟩ := Round4ActualBoundaryShrink.exists_boundary_shrink (sign 0) hr hd hdr hrR
  let E : C(PageDomain (sign 0),BoundarySpace (sign 0)) :=
    (H.symm : C(BoundarySpace (sign 0),BoundarySpace (sign 0))).comp
      (pageEmbedding (sign 0) f hf')
  refine ⟨E,H.symm.isClosedEmbedding.comp (pageEmbedding_isClosedEmbedding _ _ hf'),?_⟩
  intro θ u
  let v : Icc (-d) d := ⟨(d/r)*(u:ℝ), by
    have he : |(d/r)*(u:ℝ)| ≤ d := by
      rw [abs_mul,abs_of_pos (div_pos hd hr)]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr u.property)
        (div_pos hd hr).le).trans_eq (div_mul_cancel₀ d hr.ne')
    exact abs_le.mp he⟩
  obtain ⟨p,hp⟩ := real_family_in_page hdw (sign 0) f hf' hs v θ
  refine ⟨p,?_⟩
  apply H.injective
  change H (H.symm (pageEmbedding (sign 0) f hf' p)) = _
  rw [H.apply_symm_apply]
  let w : closedBall (0:Plane) r := ⟨((u:ℝ):Plane),by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr u.property⟩
  change pageEmbedding (sign 0) f hf' p = H
    (ExplicitPeriodicTube.diskMap (sign 0)
      (hrR.trans (ExplicitProtectedTube.radius_lt_width (sign 0))) (θ,w))
  rw [hH θ w]
  simpa only [ExplicitPeriodicTube.diskMap_apply,w,v,Complex.smul_re,Complex.smul_im,
    Complex.ofReal_re,Complex.ofReal_im,smul_eq_mul,mul_zero] using hp

/-- Transport to the actual FINITE parent used in `FiniteSingleCancellation.Filled`.
The existing whole-parent homeomorphism and its exact whole-tube equation
are explicitly consumed; no chosen-tube FilledParent is used. -/
theorem exists_finite_parent_page (sign : Fin 1 → Bool) :
    ∃ E : C(PageDomain (sign 0),FiniteKinkPlumbing.Space sign),
      IsClosedEmbedding E ∧
      (∀ p, CoreFramedTubeBridge.SingleKink.homeomorph sign (E p) ∈ boundarySet (sign 0)) ∧
      (∀ (θ : loopCircle)
          (u : Icc (-FiniteSingleCancellation.tubeRadius sign)
            (FiniteSingleCancellation.tubeRadius sign)),
        ExplicitFiniteGeneratorTubes.tube sign 0
          (θ,⟨((u:ℝ):Plane),by
            rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
            exact abs_le.mpr u.property⟩) ∈ range E) := by
  obtain ⟨F,hF,hT⟩ := exists_actual_parent_page sign
  let e := CoreFramedTubeBridge.SingleKink.homeomorph sign
  let E : C(PageDomain (sign 0),FiniteKinkPlumbing.Space sign) :=
    ⟨fun p => e.symm (F p),e.symm.continuous.comp (continuous_subtype_val.comp F.continuous)⟩
  refine ⟨E,e.symm.isClosedEmbedding.comp
    ((isClosed_boundarySet (sign 0)).isClosedEmbedding_subtypeVal.comp hF),?_,?_⟩
  · intro p
    change e (e.symm (F p)) ∈ boundarySet (sign 0)
    rw [e.apply_symm_apply]
    exact (F p).property
  · intro θ u
    obtain ⟨p,hp⟩ := hT θ u
    refine ⟨p,?_⟩
    apply e.injective
    change e (e.symm (F p)) = _
    rw [e.apply_symm_apply]
    have he := CoreFramedTubeBridge.SingleKink.homeomorph_tube sign
      (θ,⟨((u:ℝ):Plane),by
        rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
        exact abs_le.mpr u.property⟩)
    exact (congrArg Subtype.val hp).trans he.symm

end Poincare4D.Round4ActualParentPage

