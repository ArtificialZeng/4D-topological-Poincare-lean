import ActualTubeEquation

/-! Immediate consumer: the actual page exterior and ORIGINAL-radius cap
attachment in the same Filled quotient. Round-four objects are reused read-only;
their independent review is pending, not assumed passed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round5ActualCleanPage
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open Round4ActualOutsidePage Round4ActualLocalPage BoundaryPeriodicFamily

def transportedPage (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (H : BoundarySpace negative ≃ₜ BoundarySpace negative) :
    C(PageDomain negative,BoundarySpace negative) :=
  (H.symm : C(BoundarySpace negative,BoundarySpace negative)).comp (pageEmbedding negative f hf)

private theorem transported_range (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (H : BoundarySpace negative ≃ₜ BoundarySpace negative) (x : BoundarySpace negative) :
    x ∈ range (transportedPage negative f hf H) ↔ H x ∈ range (pageEmbedding negative f hf) := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    exact (H.apply_symm_apply _).symm.trans (congrArg H hp)
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    apply H.injective
    exact (H.apply_symm_apply _).trans hp

/-- Exact pullback through the actual supported boundary shrink. The ENTIRE
normal disk equation is used; no new cleanliness certificate is an input. -/
theorem transported_tube_iff {r d : ℝ} (hr : 0<r) (hd : 0<d) (hdr : d<r)
    (negative : Bool) (hrR : r<ExplicitProtectedTube.radius negative)
    (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (hs : ∀ p : Round4ActualOutsideCorrection.Strip d,
      ∃ hz : BoundaryPeriodicOutside.gamma p.1 p.2 ∈ outsideBase,
      f ⟨BoundaryPeriodicOutside.gamma p.1 p.2,hz⟩=Circle.exp (normalAngle negative p.1 p.2 0))
    (H : BoundarySpace negative ≃ₜ BoundarySpace negative)
    (hH : ∀ (θ : loopCircle) (w : closedBall (0:Plane) r),
      H (ExplicitPeriodicTube.diskMap negative
        (hrR.trans (ExplicitProtectedTube.radius_lt_width negative)) (θ,w)) =
      ExplicitPeriodicTube.diskMap negative
        ((hdr.trans hrR).trans (ExplicitProtectedTube.radius_lt_width negative))
        (θ,⟨(d/r) • (w:Plane),by
          rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (div_pos hd hr).le]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
            (div_pos hd hr).le).trans_eq (div_mul_cancel₀ d hr.ne')⟩))
    (θ : loopCircle) (w : closedBall (0:Plane) r) :
    ExplicitPeriodicTube.diskMap negative
      (hrR.trans (ExplicitProtectedTube.radius_lt_width negative)) (θ,w) ∈
      range (transportedPage negative f hf H) ↔ (w:Plane).im=0 := by
  rw [transported_range,hH,Round5ActualTubeEquation.diskMap_page_iff]
  change (d/r) • (w:Plane).im=0 ↔ _
  simp only [smul_eq_mul,mul_eq_zero,(div_pos hd hr).ne',false_or]

/-- Refinement of the SAME actual round-four page construction, now with
the exact full original finite-tube test. There is no smaller Filled model. -/
theorem exists_clean_finite_parent_page (sign : Fin 1 → Bool) :
    ∃ E : C(PageDomain (sign 0),FiniteKinkPlumbing.Space sign),
      IsClosedEmbedding E ∧
      (∀ p, CoreFramedTubeBridge.SingleKink.homeomorph sign (E p) ∈ boundarySet (sign 0)) ∧
      (∀ (θ : loopCircle) (w : closedBall (0:Plane) (FiniteSingleCancellation.tubeRadius sign)),
        ExplicitFiniteGeneratorTubes.tube sign 0 (θ,w) ∈ range E ↔ (w:Plane).im=0) := by
  let r := FiniteSingleCancellation.tubeRadius sign
  have hr : 0<r := FiniteSingleCancellation.tubeRadius_pos sign
  have hrR : r<ExplicitProtectedTube.radius (sign 0) := ExplicitFiniteGeneratorTubes.radius_lt sign 0
  obtain ⟨d,f,hd,hdr,_,_,hf,hs⟩ := exists_actual_outside_page (sign 0) hr
  have hf' : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase (sign 0) a := by
    intro side a
    have h := hf side (basePoint a)
    rw [phase_basePoint] at h
    exact h
  obtain ⟨H,hH,_⟩ := Round4ActualBoundaryShrink.exists_boundary_shrink (sign 0) hr hd hdr hrR
  let F := transportedPage (sign 0) f hf' H
  let e := CoreFramedTubeBridge.SingleKink.homeomorph sign
  let E : C(PageDomain (sign 0),FiniteKinkPlumbing.Space sign) :=
    ⟨fun p => e.symm (F p),e.symm.continuous.comp (continuous_subtype_val.comp F.continuous)⟩
  have hF : IsClosedEmbedding F := H.symm.isClosedEmbedding.comp
    (pageEmbedding_isClosedEmbedding (sign 0) f hf')
  refine ⟨E,e.symm.isClosedEmbedding.comp
    ((isClosed_boundarySet (sign 0)).isClosedEmbedding_subtypeVal.comp hF),?_,?_⟩
  · intro p
    change e (e.symm (F p)) ∈ boundarySet (sign 0)
    rw [e.apply_symm_apply]
    exact (F p).property
  · intro θ w
    let x := ExplicitPeriodicTube.diskMap (sign 0)
      (hrR.trans (ExplicitProtectedTube.radius_lt_width (sign 0))) (θ,w)
    have ht : e (ExplicitFiniteGeneratorTubes.tube sign 0 (θ,w))=(x:Space (sign 0)) :=
      CoreFramedTubeBridge.SingleKink.homeomorph_tube sign (θ,w)
    have hmem : ExplicitFiniteGeneratorTubes.tube sign 0 (θ,w) ∈ range E ↔ x ∈ range F := by
      constructor
      · rintro ⟨p,hp⟩
        refine ⟨p,Subtype.ext ?_⟩
        have h := congrArg e hp
        change e (e.symm (F p))=e (ExplicitFiniteGeneratorTubes.tube sign 0 (θ,w)) at h
        rwa [e.apply_symm_apply,ht] at h
      · rintro ⟨p,hp⟩
        refine ⟨p,?_⟩
        apply e.injective
        change e (e.symm (F p))=e (ExplicitFiniteGeneratorTubes.tube sign 0 (θ,w))
        rw [e.apply_symm_apply,ht]
        exact congrArg Subtype.val hp
    exact hmem.trans (transported_tube_iff hr hd hdr (sign 0) hrR f hf' hs H hH θ w)

/- Immediate consumer: the actual page exterior and cap attaching circles.
Choice is from the proved explicit construction above, not an input Prop. -/
def page (sign : Fin 1 → Bool) : C(PageDomain (sign 0),FiniteKinkPlumbing.Space sign) :=
  (exists_clean_finite_parent_page sign).choose

theorem page_isClosedEmbedding (sign : Fin 1 → Bool) : IsClosedEmbedding (page sign) :=
  (exists_clean_finite_parent_page sign).choose_spec.1

theorem page_mem_boundary (sign : Fin 1 → Bool) (p : PageDomain (sign 0)) :
    CoreFramedTubeBridge.SingleKink.homeomorph sign (page sign p) ∈ boundarySet (sign 0) :=
  (exists_clean_finite_parent_page sign).choose_spec.2.1 p

theorem tube_mem_page_iff (sign : Fin 1 → Bool) (θ : loopCircle)
    (w : closedBall (0:Plane) (FiniteSingleCancellation.tubeRadius sign)) :
    ExplicitFiniteGeneratorTubes.tube sign 0 (θ,w) ∈ range (page sign) ↔ (w:Plane).im=0 :=
  (exists_clean_finite_parent_page sign).choose_spec.2.2 θ w

def ribbon (sign : Fin 1 → Bool) :
    C(loopCircle × Icc (-FiniteSingleCancellation.tubeRadius sign) (FiniteSingleCancellation.tubeRadius sign),
      FiniteKinkPlumbing.Space sign) :=
  (ExplicitFiniteGeneratorTubes.tube sign 0).comp
    ⟨fun p => (p.1,⟨((p.2:ℝ):Plane),by
      rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr p.2.property⟩),
      continuous_fst.prodMk ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩

/-- The exact original full-tube/page intersection is the whole real annulus,
including both transverse edge circles. This is on the actual finite parent. -/
theorem page_inter_tube (sign : Fin 1 → Bool) :
    range (page sign) ∩ range (ExplicitFiniteGeneratorTubes.tube sign 0) = range (ribbon sign) := by
  ext x
  constructor
  · rintro ⟨hp,⟨⟨θ,w⟩,rfl⟩⟩
    have hi := (tube_mem_page_iff sign θ w).mp hp
    let u : Icc (-FiniteSingleCancellation.tubeRadius sign) (FiniteSingleCancellation.tubeRadius sign) :=
      ⟨(w:Plane).re,abs_le.mp ((Complex.abs_re_le_norm (w:Plane)).trans
        (mem_closedBall_zero_iff.mp w.property))⟩
    refine ⟨(θ,u),?_⟩
    apply congrArg (ExplicitFiniteGeneratorTubes.tube sign 0)
    refine Prod.ext rfl (Subtype.ext ?_)
    apply Complex.ext <;> simp [u,hi]
  · rintro ⟨⟨θ,u⟩,rfl⟩
    refine ⟨(tube_mem_page_iff sign θ _).mpr (by simp),⟨(θ,_),rfl⟩⟩

end Poincare4D.Round5ActualCleanPage
