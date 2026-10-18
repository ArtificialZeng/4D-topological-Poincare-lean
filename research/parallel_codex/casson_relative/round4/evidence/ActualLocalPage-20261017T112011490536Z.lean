import ActualOutsidePage

/-! Immediate consumer: gluing the actual outside graph to this complete
local annulus, then pulling the parent page back through the boundary shrink.
The actual quotient and physical port equations are retained. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualLocalPage
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GlobalPlumbingBoundaryLoop Round4ActualOutsidePage

abbrev Annulus := Icc (-gap) gap × Circle

def normalPhase (negative : Bool) (a : Circle) : Circle :=
  Circle.exp (phaseConstant negative)*unitPower negative a

private def physical (negative : Bool) (p : Annulus) : PhysicalBoundary :=
  ⟨(LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane),
    LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)), by
    have h := closed_radii p.1.property
    have h1 : ‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ =
        LocalPlumbingBoundary.firstRadius normalRadius p.1 := by
      rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.1),
        Circle.norm_coe,mul_one]
    have h2 : ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 •
        (normalPhase negative p.2:Plane)‖ = LocalPlumbingBoundary.secondRadius normalRadius p.1 := by
      rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.2.1),
        Circle.norm_coe,mul_one]
    change ((‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ ≤ portRadius ∧
      ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖ ≤ normalRadius) ∨
      (‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ ≤ normalRadius ∧
      ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖ ≤ portRadius)) ∧
      normalRadius ≤ ‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ ∧
      normalRadius ≤ ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖
    rw [h1,h2]
    refine ⟨?_,h.1,h.2.1⟩
    exact h.2.2.2.2.elim (fun he => Or.inr ⟨he.le,h.2.2.2.1⟩)
      (fun he => Or.inl ⟨h.2.2.1,he.le⟩)⟩

private theorem continuous_physical (negative : Bool) : Continuous (physical negative) := by
  apply Continuous.subtype_mk
  have hn : Continuous (normalPhase negative) := by
    cases negative
    · exact continuous_const.mul continuous_id.inv
    · exact continuous_const.mul continuous_id
  have h1 : Continuous (fun p : Annulus => LocalPlumbingBoundary.firstRadius normalRadius p.1) := by
    unfold LocalPlumbingBoundary.firstRadius
    fun_prop
  have h2 : Continuous (fun p : Annulus => LocalPlumbingBoundary.secondRadius normalRadius p.1) := by
    unfold LocalPlumbingBoundary.secondRadius
    fun_prop
  exact (h1.smul (continuous_subtype_val.comp continuous_snd)).prodMk
    (h2.smul (continuous_subtype_val.comp (hn.comp continuous_snd)))


private theorem physical_norms (negative : Bool) (p : Annulus) :
    ‖(physical negative p:Ambient).1‖ = LocalPlumbingBoundary.firstRadius normalRadius p.1 ∧
      ‖(physical negative p:Ambient).2‖ = LocalPlumbingBoundary.secondRadius normalRadius p.1 := by
  have h := closed_radii p.1.property
  constructor
  · change ‖LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane)‖ = _
    rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.1),
      Circle.norm_coe,mul_one]
  · change ‖LocalPlumbingBoundary.secondRadius normalRadius p.1 • (normalPhase negative p.2:Plane)‖ = _
    rw [norm_smul,Real.norm_of_nonneg ((by norm_num : (0:ℝ)<normalRadius).le.trans h.2.1),
      Circle.norm_coe,mul_one]

/- Immediate consumers: the actual whole-annulus gluing and tube-page equation. -/
def localPage (negative : Bool) : C(Annulus,BoundarySpace negative) :=
  ⟨localBoundaryMap negative ∘ physical negative,
    (continuous_localBoundaryMap negative).comp (continuous_physical negative)⟩

theorem localPage_isClosedEmbedding (negative : Bool) : IsClosedEmbedding (localPage negative) := by
  apply (localPage negative).continuous.isClosedEmbedding
  intro p q he
  have h := injective_localBoundaryMap negative he
  have hn := congrArg (fun x : PhysicalBoundary => ‖(x:Ambient).1‖-‖(x:Ambient).2‖) h
  rw [(physical_norms negative p).1,(physical_norms negative p).2,
    (physical_norms negative q).1,(physical_norms negative q).2,
    LocalPlumbingBoundary.radius_difference,LocalPlumbingBoundary.radius_difference] at hn
  have ht : p.1=q.1 := Subtype.ext hn
  refine Prod.ext ht (Subtype.ext ?_)
  have hc := congrArg (fun x : PhysicalBoundary => (x:Ambient).1) h
  change LocalPlumbingBoundary.firstRadius normalRadius p.1 • (p.2:Plane) =
    LocalPlumbingBoundary.firstRadius normalRadius q.1 • (q.2:Plane) at hc
  rw [ht] at hc
  exact smul_right_injective Plane
    ((by norm_num : (0:ℝ)<normalRadius).trans_le (closed_radii q.1.property).1).ne' hc

/- Immediate consumer: identifying the ENTIRE local real-diameter strip in
this annulus. This is a full physical equation, not a core-circle diagram. -/
theorem local_real_strip (negative : Bool) (t : I) (u : Ioo (-gap) gap) :
    ∃ p : Annulus, localPage negative p = closedArcPoint negative t (u,0) := by
  let c := localCoordinates negative (longitudinal negative t,(u:ℝ),0)
  have hc : c.1 ∈ Icc (-gap) gap := sigma_mem_of_between negative _ _ _
    (longitudinal_mem negative t) (abs_lt.mpr u.property)
  refine ⟨(⟨c.1,hc⟩,Circle.exp c.2.1),?_⟩
  apply congrArg (localBoundaryMap negative)
  apply Subtype.ext
  change (LocalPlumbingBoundary.firstRadius normalRadius c.1 • (Circle.exp c.2.1:Plane),
    LocalPlumbingBoundary.secondRadius normalRadius c.1 •
      (normalPhase negative (Circle.exp c.2.1):Plane)) = polarMap c
  have ha : c.2.2 + epsilon negative*c.2.1 = phaseConstant negative := by
    cases negative <;> dsimp [c,localCoordinates,angleHomeomorph,angleMap,
      liftedBaseHomeomorph,epsilon,phaseConstant] <;> ring
  have hb : normalPhase negative (Circle.exp c.2.1) = Circle.exp c.2.2 := by
    cases negative
    · change Circle.exp Real.pi * (Circle.exp c.2.1)⁻¹ = Circle.exp c.2.2
      rw [← Circle.exp_neg,← Circle.exp_add]
      congr 1
      dsimp [epsilon,phaseConstant] at ha
      linarith
    · change Circle.exp 0 * Circle.exp c.2.1 = Circle.exp c.2.2
      rw [Circle.exp_zero,one_mul]
      congr 1
      dsimp [epsilon,phaseConstant] at ha
      linarith
  rw [hb]
  rfl

def basePoint (a : Circle) : Round4ActualOutsideCorrection.PortCircle :=
  ⟨portRadius • (a:Plane), by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤portRadius),
      Circle.norm_coe,mul_one]⟩

private def normalPoint (a : Circle) : closedBall (0:Plane) normalRadius :=
  ⟨normalRadius • (a:Plane), by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
      Circle.norm_coe,mul_one]⟩

theorem phase_basePoint (a : Circle) :
    FramingInvariant.phase (basePoint a:Plane)
      (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (basePoint a).property]; norm_num)) = a := by
  apply Subtype.ext
  change (portRadius • (a:Plane))/(‖(basePoint a:Plane)‖:ℂ) = (a:Plane)
  rw [mem_sphere_zero_iff_norm.mp (basePoint a).property,Complex.real_smul]
  field_simp [portRadius]

private theorem physical_port (negative : Bool) (p : PhysicalBoundary) (a : Ports)
    (hp : (p:Ambient) = KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius≤portRadius) (localPorts negative a)) :
    (localBoundaryMap negative p:Space negative) = outsideInclusion negative (outsidePorts a) := by
  have he : (localBoundaryPoint negative p:LocalPatch negative) = localPorts negative a := by
    apply (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).injective
    apply Subtype.ext
    have h := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).apply_symm_apply ⟨p,p.property.1⟩)
    exact h.trans hp
  change localInclusion negative (localBoundaryPoint negative p) = _
  rw [he]
  exact adjunction_coherence (localPorts negative) outsidePorts a

def rightPhase (negative : Bool) (a : Circle) : Circle :=
  if negative then a⁻¹ else normalPhase negative a

private theorem normalPhase_involutive_false (a : Circle) :
    normalPhase false (normalPhase false a) = a := by
  simp only [normalPhase,unitPower,phaseConstant,Bool.false_eq_true,ite_false]
  simp [mul_comm]

private theorem right_port_physical (negative : Bool) (a : Circle) :
    KinkyPlumbing.signedSwap negative
      ((basePoint (rightPhase negative a):Plane),
        (normalPoint (normalPhase negative (rightPhase negative a)):Plane)) =
      (normalRadius • (a:Plane),portRadius • (normalPhase negative a:Plane)) := by
  cases negative
  · change (normalRadius • (normalPhase false (normalPhase false a):Plane),
      portRadius • (normalPhase false a:Plane)) = _
    rw [normalPhase_involutive_false]
  · simp only [rightPhase,ite_true,normalPhase,unitPower,phaseConstant,
      Circle.exp_zero,one_mul]
    change KinkyPlumbing.signedSwap true
      (portRadius • (a⁻¹:Plane),normalRadius • (a⁻¹:Plane)) =
        (normalRadius • (a:Plane),portRadius • (a:Plane))
    rw [KinkyPlumbing.signedSwap_apply,(KinkyPlumbing.planeTwist true).map_smul,
      (KinkyPlumbing.planeTwist true).map_smul]
    have he : KinkyPlumbing.planeTwist true (a⁻¹:Plane) = (a:Plane) := by
      change star (a⁻¹:Plane) = (a:Plane)
      have h : (a:Plane)⁻¹ = star (a:Plane) := Circle.coe_inv_eq_conj a
      exact (congrArg (star : Plane → Plane) h).trans (star_star _)
    rw [he]

/-- The first WHOLE local page boundary circle is glued to the actual
outside graph along the actual full physical port, preserving its phase. -/
theorem positive_seam (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) (a : Circle) :
    localPage negative (⟨gap,⟨(neg_le_self gap_pos.le),le_rfl⟩⟩,a) =
      outsideGraph negative f ⟨GlobalSelfPlumbing.center false+(basePoint a:Plane),
        innerPort_mem_outsideBase false (basePoint a)⟩ := by
  apply Subtype.ext
  trans outsideInclusion negative (outsidePorts (false,(basePoint a,normalPoint (normalPhase negative a))))
  · apply physical_port
    rw [GlobalPlumbingCore.localPorts_realization]
    change (LocalPlumbingBoundary.firstRadius normalRadius gap • (a:Plane),
      LocalPlumbingBoundary.secondRadius normalRadius gap • (normalPhase negative a:Plane)) = _
    norm_num [LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,gap,
      portRadius,normalRadius,basePoint,normalPoint,KinkyPlumbing.signedSwap_apply]
  · change outsideInclusion negative (_,normalPoint (normalPhase negative a)) =
      outsideInclusion negative (_,⟨normalRadius • (f _:Plane),_⟩)
    apply congrArg (outsideInclusion negative)
    refine Prod.ext rfl (Subtype.ext ?_)
    change normalRadius • (normalPhase negative a:Plane) = normalRadius • (f _:Plane)
    rw [hf false a]

/-- The second WHOLE circle uses the actual signed swap, including complex
conjugation for the negative kink. No old chosen-tube gluing is substituted. -/
theorem negative_seam (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) (a : Circle) :
    localPage negative (⟨-gap,⟨le_rfl,neg_le_self gap_pos.le⟩⟩,a) =
      outsideGraph negative f ⟨GlobalSelfPlumbing.center true+(basePoint (rightPhase negative a):Plane),
        innerPort_mem_outsideBase true (basePoint (rightPhase negative a))⟩ := by
  apply Subtype.ext
  trans outsideInclusion negative (outsidePorts
    (true,(basePoint (rightPhase negative a),normalPoint (normalPhase negative (rightPhase negative a)))))
  · apply physical_port
    rw [GlobalPlumbingCore.localPorts_realization]
    change (LocalPlumbingBoundary.firstRadius normalRadius (-gap) • (a:Plane),
      LocalPlumbingBoundary.secondRadius normalRadius (-gap) • (normalPhase negative a:Plane)) =
        KinkyPlumbing.signedSwap negative _
    rw [right_port_physical]
    norm_num [LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,gap,portRadius,normalRadius]
  · change outsideInclusion negative (_,normalPoint (normalPhase negative (rightPhase negative a))) =
      outsideInclusion negative (_,⟨normalRadius • (f _:Plane),_⟩)
    apply congrArg (outsideInclusion negative)
    refine Prod.ext rfl (Subtype.ext ?_)
    change normalRadius • (normalPhase negative (rightPhase negative a):Plane) =
      normalRadius • (f _:Plane)
    rw [hf true (rightPhase negative a)]

/- Immediate consumer: the actual page's full port-fiber computation. -/
private theorem basePoint_surjective : Surjective basePoint := by
  intro v
  have hn : (v:Plane)≠0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num)
  refine ⟨FramingInvariant.phase v hn,?_⟩
  apply Subtype.ext
  change portRadius • ((v:Plane)/(‖(v:Plane)‖:ℂ)) = (v:Plane)
  rw [mem_sphere_zero_iff_norm.mp v.property,Complex.real_smul]
  field_simp [portRadius]

private theorem rightPhase_involutive (negative : Bool) (a : Circle) :
    rightPhase negative (rightPhase negative a) = a := by
  cases negative
  · exact normalPhase_involutive_false a
  · change (a⁻¹)⁻¹=a
    exact inv_inv a

def pagePorts (negative : Bool) (p : Bool × Circle) : Annulus :=
  if p.1 then (⟨-gap,⟨le_rfl,neg_le_self gap_pos.le⟩⟩,rightPhase negative p.2)
  else (⟨gap,⟨neg_le_self gap_pos.le,le_rfl⟩⟩,p.2)

def basePorts (p : Bool × Circle) : outsideBase :=
  ⟨GlobalSelfPlumbing.center p.1+(basePoint p.2:Plane),innerPort_mem_outsideBase p.1 (basePoint p.2)⟩

/- This is the concrete pair-of-pants plus annulus surface domain, with the
two proved physical boundary-circle equations. Its embedding is proved below,
not assumed in its definition. -/
abbrev PageDomain (negative : Bool) := AdjunctionSpace (pagePorts negative) basePorts

private theorem page_seam (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) (p : Bool × Circle) :
    localPage negative (pagePorts negative p) = outsideGraph negative f (basePorts p) := by
  rcases p with ⟨b,a⟩
  cases b
  · exact positive_seam negative f hf a
  · change localPage negative (⟨-gap,_⟩,rightPhase negative a) =
      outsideGraph negative f ⟨GlobalSelfPlumbing.center true+(basePoint a:Plane),_⟩
    have he := negative_seam negative f hf (rightPhase negative a)
    simpa only [rightPhase_involutive] using he

private theorem page_cross_fiber (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a)
    (p : Annulus) (z : outsideBase) :
    localPage negative p = outsideGraph negative f z ↔
      ∃ a : Bool × Circle, pagePorts negative a = p ∧ basePorts a = z := by
  constructor
  · intro he
    have hval := congrArg Subtype.val he
    obtain ⟨v,_,hv⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts
      injective_outsidePorts _ _).mp hval
    obtain ⟨a,ha⟩ := basePoint_surjective v.2.1
    have hz : basePorts (v.1,a) = z := by
      apply Subtype.ext
      change GlobalSelfPlumbing.center v.1+(basePoint a:Plane) = (z:Plane)
      rw [ha]
      exact congrArg (fun x : Outside => (x.1:Plane)) hv
    refine ⟨(v.1,a),?_,hz⟩
    apply (localPage_isClosedEmbedding negative).injective
    exact (page_seam negative f hf (v.1,a)).trans ((congrArg (outsideGraph negative f) hz).trans he.symm)
  · rintro ⟨a,rfl,rfl⟩
    exact page_seam negative f hf a

private def pageRep (negative : Bool) (f : C(outsideBase,Circle)) :
    C(Annulus ⊕ outsideBase,BoundarySpace negative) :=
  ⟨Sum.elim (localPage negative) (outsideGraph negative f),
    Continuous.sumElim (localPage negative).continuous (outsideGraph negative f).continuous⟩

/-- An actual homeomorphism from the explicit pants-plus-annulus surface
quotient onto its image in the original physical parent boundary. The proof
checks every quotient cross fiber, so there are no extra intersections of
the two whole page pieces. Local flatness and compression are not claimed. -/
def pageHomeomorph (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) :
    PageDomain negative ≃ₜ range (pageRep negative f) := by
  let F : Annulus ⊕ outsideBase → range (pageRep negative f) :=
    fun p => ⟨pageRep negative f p,mem_range_self p⟩
  have hF : Continuous F := (pageRep negative f).continuous.subtype_mk _
  have hq : IsQuotientMap F := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨z,p,rfl⟩; exact ⟨p,rfl⟩) hF
  exact adjunctionHomeomorphOfFibers (pagePorts negative) basePorts F hq
    (fun _ _ he => (localPage_isClosedEmbedding negative).injective (congrArg Subtype.val he))
    (fun _ _ he => (outsideGraph_isClosedEmbedding negative f).injective (congrArg Subtype.val he))
    (fun p z => by
      constructor
      · intro he
        exact (page_cross_fiber negative f hf p z).mp (congrArg Subtype.val he)
      · intro he
        exact Subtype.ext ((page_cross_fiber negative f hf p z).mpr he))

def pageEmbedding (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) :
    C(PageDomain negative,BoundarySpace negative) :=
  ⟨fun p => (pageHomeomorph negative f hf p:BoundarySpace negative),
    continuous_subtype_val.comp (pageHomeomorph negative f hf).continuous⟩

theorem pageEmbedding_isClosedEmbedding (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) :
    IsClosedEmbedding (pageEmbedding negative f hf) :=
  (isCompact_range (pageRep negative f).continuous).isClosed.isClosedEmbedding_subtypeVal.comp
    (pageHomeomorph negative f hf).isClosedEmbedding

theorem range_pageEmbedding (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (b : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center b+(basePoint a:Plane),
      innerPort_mem_outsideBase b (basePoint a)⟩ = normalPhase negative a) :
    range (pageEmbedding negative f hf) = range (localPage negative) ∪ range (outsideGraph negative f) := by
  have he : range (pageEmbedding negative f hf) = range (pageRep negative f) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact (pageHomeomorph negative f hf p).property
    · intro hx
      exact ⟨(pageHomeomorph negative f hf).symm ⟨x,hx⟩,
        congrArg Subtype.val ((pageHomeomorph negative f hf).apply_symm_apply _)⟩
  rw [he]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    cases p with
    | inl p => exact Or.inl ⟨p,rfl⟩
    | inr p => exact Or.inr ⟨p,rfl⟩
  · rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
    · exact ⟨Sum.inl p,rfl⟩
    · exact ⟨Sum.inr p,rfl⟩

end Poincare4D.Round4ActualLocalPage
