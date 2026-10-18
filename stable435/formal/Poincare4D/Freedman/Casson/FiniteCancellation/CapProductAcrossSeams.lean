import Poincare4D.Freedman.Casson.FiniteCancellation.ActualCapNeighborhood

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

private theorem cap_eq_parentCollar (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (p : Inner r) (q : Outer r) :
    capProduct negative hr hr0 p=parentCollar negative hr hr0 hstrip q ↔ seamCondition p q := by
  constructor
  · intro h
    obtain ⟨a,ha,hq⟩ := (adjunction_cell_eq_lower_iff (handleAttach r) (restrictedTube negative hr)
      (injective_restrictedTube negative hr) (p.2.1,edge hr0 p.1 p.2.2)
      (extendedTube negative hr hr0 hstrip q).val).mp h
    have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext hq)
    have hn := congrArg (fun c : ExplicitProtectedTube.SolidTorus negative=>(c.2:Plane)) he
    have hn' := congrArg (fun c : HandleDisk×closedBall (0:Plane) r=>(c.2:Plane)) ha
    change (a.2:Plane)=stripPoint r (collarWidth negative r) q.1 q.2.1.2 q.2.2 at hn
    have hw : stripPoint r (collarWidth negative r) p.1 0 p.2.2=
        stripPoint r (collarWidth negative r) q.1 q.2.1.2 q.2.2 :=
      (edge_eq_strip hr0 _ _ _).symm.trans (hn'.symm.trans hn)
    have hh := @injective_stripPoint r hr0 (collarWidth negative r)
      (collarWidth_pos negative hr hstrip) (p.1,0,p.2.2) (q.1,q.2.1.2,q.2.2) hw
    refine ⟨congrArg (fun c : Bool×unitInterval×Transverse r=>c.1) hh,
      congrArg (fun c : Bool×unitInterval×Transverse r=>c.2.2) hh,
      (congrArg (fun c : Bool×unitInterval×Transverse r=>c.2.1) hh).symm,?_⟩
    have hx := congrArg (fun c : HandleDisk×closedBall (0:Plane) r=>(c.1:Plane)) ha
    have hθ := congrArg (fun c : ExplicitProtectedTube.SolidTorus negative=>c.1) he
    change circlePoint a.1=(p.2.1:Plane) at hx
    exact hx.symm.trans (congrArg circlePoint hθ)
  · rintro ⟨hb,hv,ht,hx⟩
    have hp : p.2.1=(handleAttach r (q.2.1.1,edge hr0 q.1 q.2.2)).1 := Subtype.ext hx
    change capProduct negative hr hr0 (p.1,p.2.1,p.2.2)=_
    rw [hb,hv,hp]
    exact (capProduct_parentCollar_seam negative hr hr0 hstrip _ _ _).trans
      (congrArg (parentCollar negative hr hr0 hstrip)
        (Prod.ext rfl (Prod.ext (Prod.ext rfl ht.symm) rfl)))

def actualPieces (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    C(Inner r ⊕ Outer r,Filled negative hr) :=
  ⟨Sum.elim (capProduct negative hr hr0) (parentCollar negative hr hr0 hstrip),
    (capProduct negative hr hr0).continuous.sumElim (parentCollar negative hr hr0 hstrip).continuous⟩

private theorem pieces_fibers (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (p q : Inner r ⊕ Outer r) :
    actualPieces negative hr hr0 hstrip p=actualPieces negative hr hr0 hstrip q ↔ cover p=cover q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact ⟨fun h=>congrArg innerCover ((isClosedEmbedding_capProduct negative hr hr0).injective h),
        fun h=>congrArg (capProduct negative hr hr0) (injective_innerCover h)⟩
    | inr q => exact (cap_eq_parentCollar negative hr hr0 hstrip p q).trans (innerCover_eq_outerCover p q).symm
  | inr p =>
    cases q with
    | inl q =>
      exact (eq_comm.trans (cap_eq_parentCollar negative hr hr0 hstrip q p)).trans
        ((innerCover_eq_outerCover q p).symm.trans eq_comm)
    | inr q =>
      exact ⟨fun h=>congrArg outerCover (injective_parentCollar negative hr hr0 hstrip h),
        fun h=>congrArg (parentCollar negative hr hr0 hstrip) (injective_outerCover h)⟩

private theorem factors (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    Function.FactorsThrough (actualPieces negative hr hr0 hstrip) (cover (r:=r)) := by
  intro p q h
  exact (pieces_fibers negative hr hr0 hstrip p q).mpr h

/-- Actual product of the TWO whole disks and a closed transverse interval,
including an outward collar ACROSS EACH ENTIRE CAP/PARENT SEAM. -/
def seamProduct (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    C(ProductSource r,Filled negative hr) :=
  quotient_cover.lift (actualPieces negative hr hr0 hstrip) (factors negative hr hr0 hstrip)

theorem seamProduct_pieces (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (p : Inner r ⊕ Outer r) :
    seamProduct negative hr hr0 hstrip (cover p)=actualPieces negative hr hr0 hstrip p :=
  congrArg (fun f : C(Inner r ⊕ Outer r,Filled negative hr)=>f p)
    (quotient_cover.lift_comp (actualPieces negative hr hr0 hstrip) (factors negative hr hr0 hstrip))

theorem isClosedEmbedding_seamProduct (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (seamProduct negative hr hr0 hstrip) := by
  apply (seamProduct negative hr hr0 hstrip).continuous.isClosedEmbedding
  intro p q h
  obtain ⟨p,rfl⟩ := surjective_cover p
  obtain ⟨q,rfl⟩ := surjective_cover q
  rw [seamProduct_pieces,seamProduct_pieces] at h
  exact (pieces_fibers negative hr hr0 hstrip p q).mp h

theorem seamProduct_mem_sphere (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (p : ProductSource r) :
    (cancellationBall negative hr0 hr (seamProduct negative hr hr0 hstrip p):StandardKirbyReference.E4)∈sphere 0 1 := by
  obtain ⟨p,rfl⟩ := surjective_cover p
  rw [seamProduct_pieces]
  cases p with
  | inl p => exact capProduct_mem_sphere negative hr hr0 p
  | inr p => exact parentCollar_mem_sphere negative hr hr0 hstrip p

/-- The constructed seam product in the ACTUAL cancelled boundary sphere. -/
def sphereSeamProduct (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    C(ProductSource r,sphere (0:StandardKirbyReference.E4) 1) :=
  ⟨fun p=>⟨cancellationBall negative hr0 hr (seamProduct negative hr hr0 hstrip p),
      seamProduct_mem_sphere negative hr hr0 hstrip p⟩,
    (continuous_subtype_val.comp ((cancellationBall negative hr0 hr).continuous.comp
      (seamProduct negative hr hr0 hstrip).continuous)).subtype_mk _⟩

theorem isClosedEmbedding_sphereSeamProduct (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (sphereSeamProduct negative hr hr0 hstrip) := by
  apply (sphereSeamProduct negative hr hr0 hstrip).continuous.isClosedEmbedding
  intro p q h
  apply (isClosedEmbedding_seamProduct negative hr hr0 hstrip).injective
  apply (cancellationBall negative hr0 hr).injective
  exact Subtype.ext (congrArg (fun z : sphere (0:StandardKirbyReference.E4) 1 => (z:StandardKirbyReference.E4)) h)

/-! Immediate consumer: identify this product's middle slice with the OLD
actual compression, including the full parent ribbon beyond the seams. -/
private theorem parentCollar_middle_in_compression (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (b : Bool) (θ : loopCircle) (t : unitInterval) :
    ∃q : Compression negative hr hr0 hstrip.le,
      compressionMap negative hr hr0 hstrip.le q=
        parentCollar negative hr hr0 hstrip (b,(θ,t),⟨0,by constructor <;> linarith⟩) := by
  let v : Transverse r := ⟨0,by constructor <;> linarith⟩
  let p : Outer r := (b,(θ,t),v)
  let s : ℝ := r+collarWidth negative r
  have hs : s<ExplicitProtectedTube.radius negative := by
    dsimp [s,collarWidth]
    have := min_le_left (ExplicitProtectedTube.radius negative) GeneratorOutsideRibbon.radius
    linarith
  have hsstrip : s≤GeneratorOutsideRibbon.radius := by
    dsimp [s,collarWidth]
    have := min_le_right (ExplicitProtectedTube.radius negative) GeneratorOutsideRibbon.radius
    linarith
  have hn : ‖stripPoint r (collarWidth negative r) b t v‖≤ s :=
    norm_stripPoint_le hr0 (collarWidth_pos negative hr hstrip) b t v
  have hsurf : ((extendedTube negative hr hr0 hstrip p):Space negative)∈
      GeneratorSeifertSurface.markedSurfaceSet negative := by
    change restrictedTube negative hs (θ,⟨stripPoint r (collarWidth negative r) b t v,
      mem_closedBall_zero_iff.mpr hn⟩)∈_
    apply (GeneratorSeifertSurface.restrictedTube_mem_markedSurfaceSet_iff negative hs hsstrip _).mpr
    rfl
  let k : KeptSurface negative hr := ⟨extendedTube negative hr hr0 hstrip p,hsurf,
    extendedTube_not_openTube negative hr hr0 hstrip p⟩
  exact ⟨adjunctionLower (i:=GeneratorCompression.capAttach)
    (keptAttach negative hr hr0 hstrip.le) k,rfl⟩

/-- The ENTIRE middle slice of this concrete 3D product lies on the OLD
actual compression disk. This includes all points of both closed caps,
the complete paired seam circles, and an outward parent ribbon. -/
theorem seamProduct_middle_in_compression (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (p : Bool×closedBall (0:Plane) 2) :
    ∃q : Compression negative hr hr0 hstrip.le,
      compressionMap negative hr hr0 hstrip.le q=
        seamProduct negative hr hr0 hstrip (p.1,p.2,⟨0,by constructor <;> linarith⟩) := by
  obtain ⟨q,hq⟩ := surjective_cover (r:=r) (p.1,p.2,⟨0,by constructor <;> linarith⟩)
  rw [←hq,seamProduct_pieces]
  cases q with
  | inl q =>
    have hv := congrArg (fun a : ProductSource r=>a.2.2) hq
    change q.2.2=⟨0,by constructor <;> linarith⟩ at hv
    refine ⟨adjunctionCell GeneratorCompression.capAttach (keptAttach negative hr hr0 hstrip.le) (q.1,q.2.1),?_⟩
    change capMap negative hr hr0 (q.1,q.2.1)=capProduct negative hr hr0 q
    rw [←capProduct_middle]
    exact congrArg (capProduct negative hr hr0) (Prod.ext rfl (Prod.ext rfl hv.symm))
  | inr q =>
    have hv := congrArg (fun a : ProductSource r=>a.2.2) hq
    change q.2.2=⟨0,by constructor <;> linarith⟩ at hv
    obtain ⟨d,hd⟩ := parentCollar_middle_in_compression negative hr hr0 hstrip q.1 q.2.1.1 q.2.1.2
    exact ⟨d,hd.trans (congrArg (parentCollar negative hr hr0 hstrip)
      (Prod.ext rfl (Prod.ext rfl hv.symm)))⟩

/-! Immediate consumer: a clean actual product chart, not merely a moving
family of subsets. Exclude every old-disk sheet off the middle slice. -/
private theorem extendedTube_mem_marked_iff (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (p : Outer r) :
    ((extendedTube negative hr hr0 hstrip p):Space negative)∈
      GeneratorSeifertSurface.markedSurfaceSet negative ↔ (p.2.2:ℝ)=0 := by
  let s : ℝ := r+collarWidth negative r
  have hs : s<ExplicitProtectedTube.radius negative := by
    dsimp [s,collarWidth]
    have := min_le_left (ExplicitProtectedTube.radius negative) GeneratorOutsideRibbon.radius
    linarith
  have hsstrip : s≤GeneratorOutsideRibbon.radius := by
    dsimp [s,collarWidth]
    have := min_le_right (ExplicitProtectedTube.radius negative) GeneratorOutsideRibbon.radius
    linarith
  have hn : ‖stripPoint r (collarWidth negative r) p.1 p.2.1.2 p.2.2‖≤ s :=
    norm_stripPoint_le hr0 (collarWidth_pos negative hr hstrip) _ _ _
  change restrictedTube negative hs (p.2.1.1,
    ⟨stripPoint r (collarWidth negative r) p.1 p.2.1.2 p.2.2,mem_closedBall_zero_iff.mpr hn⟩)∈_ ↔ _
  exact GeneratorSeifertSurface.restrictedTube_mem_markedSurfaceSet_iff negative hs hsstrip _

private theorem capProduct_mem_compression_iff (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (p : Inner r) :
    capProduct negative hr hr0 p∈range (compressionMap negative hr hr0 hstrip.le) ↔ (p.2.2:ℝ)=0 := by
  constructor
  · rintro ⟨q,hq⟩
    induction q using Quot.ind with
    | mk q =>
      cases q with
      | inl q =>
        change capMap negative hr hr0 q=capProduct negative hr hr0 p at hq
        rw [←capProduct_middle] at hq
        have he := (isClosedEmbedding_capProduct negative hr hr0).injective hq
        exact (congrArg (fun a : Inner r=>(a.2.2:ℝ)) he).symm
      | inr q =>
        obtain ⟨a,ha,haq⟩ := (adjunction_cell_eq_lower_iff (handleAttach r) (restrictedTube negative hr)
          (injective_restrictedTube negative hr) (p.2.1,edge hr0 p.1 p.2.2) q.val.val).mp hq.symm
        have hsurf := q.property.1
        change q.val.val∈GeneratorSeifertSurface.markedSurfaceSet negative at hsurf
        rw [←haq] at hsurf
        have hv := (GeneratorSeifertSurface.restrictedTube_mem_markedSurfaceSet_iff negative hr hstrip.le a).mp hsurf
        have hw := congrArg (fun c : HandleDisk×closedBall (0:Plane) r=>(c.2:Plane).im) ha
        exact hw.symm.trans hv
  · intro hv
    have he : p.2.2=(⟨0,by constructor <;> linarith⟩ : Transverse r) := Subtype.ext hv
    refine ⟨adjunctionCell GeneratorCompression.capAttach (keptAttach negative hr hr0 hstrip.le) (p.1,p.2.1),?_⟩
    change capMap negative hr hr0 (p.1,p.2.1)=capProduct negative hr hr0 p
    rw [←capProduct_middle]
    exact congrArg (capProduct negative hr hr0) (Prod.ext rfl (Prod.ext rfl he.symm))

private theorem parentCollar_mem_compression_iff (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (p : Outer r) :
    parentCollar negative hr hr0 hstrip p∈range (compressionMap negative hr hr0 hstrip.le) ↔ (p.2.2:ℝ)=0 := by
  constructor
  · rintro ⟨q,hq⟩
    induction q using Quot.ind with
    | mk q =>
      cases q with
      | inl q =>
        change capMap negative hr hr0 q=parentCollar negative hr hr0 hstrip p at hq
        rw [←capProduct_middle] at hq
        have he := (cap_eq_parentCollar negative hr hr0 hstrip _ p).mp hq
        exact (congrArg (fun v : Transverse r=>(v:ℝ)) he.2.1).symm
      | inr q =>
        have he := Manifold.Attachment.adjunctionLower_injective (handleAttach r)
          (restrictedTube negative hr) injective_handleAttach hq
        have hsurf := q.property.1
        change q.val.val∈GeneratorSeifertSurface.markedSurfaceSet negative at hsurf
        rw [he] at hsurf
        exact (extendedTube_mem_marked_iff negative hr hr0 hstrip p).mp hsurf
  · intro hv
    have he : p.2.2=(⟨0,by constructor <;> linarith⟩ : Transverse r) := Subtype.ext hv
    obtain ⟨q,hq⟩ := parentCollar_middle_in_compression negative hr hr0 hstrip p.1 p.2.1.1 p.2.1.2
    exact ⟨q,hq.trans (congrArg (parentCollar negative hr hr0 hstrip)
      (Prod.ext rfl (Prod.ext rfl he.symm)))⟩

/-- Exact ambient intersection with the ENTIRE old actual compression:
inside this concrete cap-and-seam product the disk is exactly v=0.
No off-middle cap, port, or parent-tube points are suppressed. -/
theorem seamProduct_mem_compression_iff (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (p : ProductSource r) :
    seamProduct negative hr hr0 hstrip p∈range (compressionMap negative hr hr0 hstrip.le) ↔ (p.2.2:ℝ)=0 := by
  obtain ⟨p,rfl⟩ := surjective_cover p
  rw [seamProduct_pieces]
  cases p with
  | inl p => exact capProduct_mem_compression_iff negative hr hr0 hstrip p
  | inr p => exact parentCollar_mem_compression_iff negative hr hr0 hstrip p

theorem sphereSeamProduct_mem_disk_iff (negative : Bool)
    (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r)
    (hstrip : r<GeneratorOutsideRibbon.radius) (p : ProductSource r) :
    sphereSeamProduct negative hr hr0 hstrip p∈range (sphereCompression negative hr0 hr hstrip.le) ↔ (p.2.2:ℝ)=0 := by
  rw [←seamProduct_mem_compression_iff negative hr hr0 hstrip p]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,(cancellationBall negative hr0 hr).injective ?_⟩
    exact Subtype.ext (congrArg (fun z : sphere (0:StandardKirbyReference.E4) 1=>(z:StandardKirbyReference.E4)) hq)
  · rintro ⟨q,hq⟩
    refine ⟨q,?_⟩
    apply Subtype.ext
    exact congrArg (fun x : Filled negative hr=>(cancellationBall negative hr0 hr x:StandardKirbyReference.E4)) hq

end Poincare4D.Round6CapProductAcrossSeams
