import ActualCapNeighborhood

/-! Immediate consumer: local flatness of the OLD compressed spanning disk
at every cap and every cap/parent seam. Construct a genuine three-dimensional
product, with explicit disk-coordinate source, rather than assuming a collar. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round6CapProductAcrossSeams
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorCompressionSphere
open Round6ActualCapNeighborhood
variable {r : ℝ}

abbrev Inner (r : ℝ) := Bool×HandleDisk×Transverse r
abbrev Outer (r : ℝ) := CollarSource r
abbrev ProductSource (r : ℝ) := Bool×closedBall (0:Plane) 2×Transverse r

private def circlePoint (θ : loopCircle) : Plane := (AddCircle.homeomorphCircle one_ne_zero θ:Circle)

private theorem norm_circlePoint (θ : loopCircle) : ‖circlePoint θ‖=1 := Circle.norm_coe _

private theorem injective_circlePoint : Function.Injective circlePoint := by
  intro p q h
  exact (AddCircle.homeomorphCircle one_ne_zero).injective (Subtype.ext h)

private theorem continuous_circlePoint : Continuous circlePoint :=
  continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous

def innerCover : C(Inner r,ProductSource r) where
  toFun p := (p.1,⟨p.2.1,mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.1.property).trans (by norm_num : (1:ℝ)≤2))⟩,p.2.2)
  continuous_toFun := continuous_fst.prodMk
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_snd))

private theorem shell_norm (θ : loopCircle) (t : unitInterval) :
    ‖(1+(t:ℝ)) • circlePoint θ‖=1+(t:ℝ) := by
  have h : 0≤1+(t:ℝ) := by have ht := t.property.1; linarith
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,norm_circlePoint,mul_one]

def outerCover : C(Outer r,ProductSource r) :=
  ⟨fun p => (p.1,⟨(1+(p.2.1.2:ℝ)) • circlePoint p.2.1.1,
      mem_closedBall_zero_iff.mpr (by rw [shell_norm]; have ht := p.2.1.2.property.2; linarith)⟩,p.2.2),
    continuous_fst.prodMk
    ((((continuous_const.add (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))).smul
      (continuous_circlePoint.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_snd))⟩

private theorem outerCover_norm (p : Outer r) : ‖((outerCover p).2.1:Plane)‖=1+(p.2.1.2:ℝ) :=
  shell_norm _ _

private theorem injective_innerCover : Function.Injective (innerCover (r:=r)) := by
  intro p q h
  change (p.1,_,p.2.2)=(q.1,_,q.2.2) at h
  exact Prod.ext (congrArg (fun a : ProductSource r=>a.1) h) (Prod.ext
    (Subtype.ext (congrArg (fun a : ProductSource r => (a.2.1:Plane)) h))
    (congrArg (fun a : ProductSource r=>a.2.2) h))

private theorem injective_outerCover : Function.Injective (outerCover (r:=r)) := by
  intro p q h
  have hn := congrArg (fun a : ProductSource r=>‖(a.2.1:Plane)‖) h
  rw [outerCover_norm,outerCover_norm] at hn
  have ht : p.2.1.2=q.2.1.2 := Subtype.ext (by linarith)
  have he := congrArg (fun a : ProductSource r=>(a.2.1:Plane)) h
  change (1+(p.2.1.2:ℝ)) • circlePoint p.2.1.1=(1+(q.2.1.2:ℝ)) • circlePoint q.2.1.1 at he
  rw [ht] at he
  have hc : (1+(q.2.1.2:ℝ))≠0 := by have := q.2.1.2.property.1; linarith
  have hθ := injective_circlePoint ((smul_right_injective Plane hc) he)
  exact Prod.ext (congrArg (fun a : ProductSource r=>a.1) h) (Prod.ext (Prod.ext hθ ht)
    (congrArg (fun a : ProductSource r=>a.2.2) h))

private def seamCondition (p : Inner r) (q : Outer r) : Prop :=
  p.1=q.1 ∧ p.2.2=q.2.2 ∧ q.2.1.2=0 ∧ (p.2.1:Plane)=circlePoint q.2.1.1

private theorem innerCover_eq_outerCover (p : Inner r) (q : Outer r) :
    innerCover p=outerCover q ↔ seamCondition p q := by
  constructor
  · intro h
    have hn := congrArg (fun a : ProductSource r=>‖(a.2.1:Plane)‖) h
    change ‖(p.2.1:Plane)‖=‖((outerCover q).2.1:Plane)‖ at hn
    rw [outerCover_norm] at hn
    have hp := mem_closedBall_zero_iff.mp p.2.1.property
    have ht : q.2.1.2=0 := Subtype.ext (by have := q.2.1.2.property.1; change _=0; linarith)
    refine ⟨congrArg Prod.fst h,congrArg (fun a : ProductSource r=>a.2.2) h,ht,?_⟩
    have he := congrArg (fun a : ProductSource r=>(a.2.1:Plane)) h
    change (p.2.1:Plane)=(1+(q.2.1.2:ℝ)) • circlePoint q.2.1.1 at he
    simpa only [ht,Set.Icc.coe_zero,add_zero,one_smul] using he
  · rintro ⟨hb,hv,ht,hx⟩
    apply Prod.ext hb
    apply Prod.ext ?_ hv
    apply Subtype.ext
    change (p.2.1:Plane)=(1+(q.2.1.2:ℝ)) • circlePoint q.2.1.1
    simpa only [ht,Set.Icc.coe_zero,add_zero,one_smul] using hx

def cover : C(Inner r ⊕ Outer r,ProductSource r) :=
  ⟨Sum.elim innerCover outerCover,innerCover.continuous.sumElim outerCover.continuous⟩

private theorem surjective_cover : Function.Surjective (cover (r:=r)) := by
  rintro ⟨b,x,v⟩
  by_cases hx : ‖(x:Plane)‖≤1
  · exact ⟨Sum.inl (b,⟨x,mem_closedBall_zero_iff.mpr hx⟩,v),rfl⟩
  · have hn : 0<‖(x:Plane)‖ := zero_lt_one.trans (lt_of_not_ge hx)
    let θ : loopCircle := (AddCircle.homeomorphCircle one_ne_zero).symm
      (FramingInvariant.phase x (norm_pos_iff.mp hn))
    let t : unitInterval := ⟨‖(x:Plane)‖-1,by
      constructor
      · linarith [lt_of_not_ge hx]
      · have := mem_closedBall_zero_iff.mp x.property; linarith⟩
    refine ⟨Sum.inr (b,(θ,t),v),?_⟩
    change outerCover (b,(θ,t),v)=(b,x,v)
    refine Prod.ext ?_ ?_
    · rfl
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    change (1+(‖(x:Plane)‖-1)) • circlePoint θ=(x:Plane)
    have hc : circlePoint θ=(x:Plane)/(‖(x:Plane)‖:Plane) := by
      dsimp [circlePoint,θ]
      rw [Homeomorph.apply_symm_apply]
      rfl
    rw [hc,show (1+(‖(x:Plane)‖-1))=‖(x:Plane)‖ by ring,Complex.real_smul]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn.ne')

private theorem quotient_cover : IsQuotientMap (cover (r:=r)) :=
  cover.continuous.isClosedMap.isQuotientMap cover.continuous surjective_cover

private theorem injective_handleAttach : Function.Injective (handleAttach r) := by
  intro a b h
  have hθ : a.1=b.1 := injective_circlePoint (congrArg (fun p : HandleDisk×closedBall (0:Plane) r => (p.1:Plane)) h)
  exact Prod.ext hθ (congrArg (fun p : HandleDisk×closedBall (0:Plane) r=>p.2) h)

private theorem injective_restrictedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (restrictedTube negative hr) := by
  intro a b h
  have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun c : ExplicitProtectedTube.SolidTorus negative=>c.1) he)
    (Subtype.ext (congrArg (fun c : ExplicitProtectedTube.SolidTorus negative=>(c.2:Plane)) he))

/- The elementary strip calculations are deliberately re-used through the
actual collar's full tube embedding. No cleanliness or neighborhood premise. -/
private theorem injective_parentCollar (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    Function.Injective (parentCollar negative hr hr0 hstrip) := by
  intro p q h
  have hp := Manifold.Attachment.adjunctionLower_injective (handleAttach r)
    (restrictedTube negative hr) injective_handleAttach h
  have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext hp)
  have hw := congrArg (fun a : ExplicitProtectedTube.SolidTorus negative => (a.2:Plane)) he
  change stripPoint r (collarWidth negative r) p.1 p.2.1.2 p.2.2=
    stripPoint r (collarWidth negative r) q.1 q.2.1.2 q.2.2 at hw
  have hh := @Round6ActualCapNeighborhood.injective_stripPoint r hr0 (collarWidth negative r)
    (Round6ActualCapNeighborhood.collarWidth_pos negative hr hstrip)
      (p.1,p.2.1.2,p.2.2) (q.1,q.2.1.2,q.2.2) hw
  exact Prod.ext (congrArg (fun a : Bool×unitInterval×Transverse r=>a.1) hh)
    (Prod.ext (Prod.ext (congrArg (fun a : ExplicitProtectedTube.SolidTorus negative=>a.1) he)
      (congrArg (fun a : Bool×unitInterval×Transverse r=>a.2.1) hh))
      (congrArg (fun a : Bool×unitInterval×Transverse r=>a.2.2) hh))

end Poincare4D.Round6CapProductAcrossSeams
