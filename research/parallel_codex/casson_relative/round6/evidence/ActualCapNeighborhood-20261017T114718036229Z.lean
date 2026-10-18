import GeneratorFiniteSpanningDisk

/-! Immediate consumer: an actual product collar of the two original child
caps ACROSS their complete attaching-circle seams, as a prerequisite for a
product neighborhood of `finiteSpanningDisk`. No disk neighborhood is an input.
All normal endpoints below lie on the original radius-r circle. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round6ActualCapNeighborhood
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge
open GeneratorRadiusChange GeneratorCompression GeneratorCompressionBoundary GeneratorCompressionSphere
variable {r : ℝ}

abbrev Transverse (r : ℝ) := Icc (-r/2) (r/2)

def halfChord (r : ℝ) (v : Transverse r) : ℝ := Real.sqrt (r*r-(v:ℝ)^2)

private theorem chord_pos (hr0 : 0<r) (v : Transverse r) : 0<halfChord r v := by
  apply Real.sqrt_pos.2
  have h1 := v.property.1
  have h2 := v.property.2
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]

private theorem chord_sq (hr0 : 0<r) (v : Transverse r) :
    (halfChord r v)^2+(v:ℝ)^2=r^2 := by
  have h := (chord_pos hr0 v)
  have hb : 0≤r*r-(v:ℝ)^2 := by
    have h1 := v.property.1
    have h2 := v.property.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  rw [halfChord,Real.sq_sqrt hb]
  ring

/-- Concrete normal-circle endpoints and their outward real-normal collars. -/
def stripPoint (r η : ℝ) (b : Bool) (t : unitInterval) (v : Transverse r) : Plane :=
  ⟨(if b then 1 else -1)*(halfChord r v+η*(t:ℝ)),v⟩

private theorem norm_stripPoint_sq (hr0 : 0<r) (η : ℝ) (b : Bool)
    (t : unitInterval) (v : Transverse r) :
    ‖stripPoint r η b t v‖^2=r^2+2*halfChord r v*η*(t:ℝ)+(η*(t:ℝ))^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h := chord_sq hr0 v
  cases b <;> simp only [stripPoint,Bool.false_eq_true,↓reduceIte,neg_one_mul,one_mul] <;> nlinarith

private theorem norm_stripPoint_zero (hr0 : 0<r) (η : ℝ) (b : Bool) (v : Transverse r) :
    ‖stripPoint r η b 0 v‖=r := by
  have h := norm_stripPoint_sq hr0 η b 0 v
  have hn := norm_nonneg (stripPoint r η b 0 v)
  norm_num at h
  nlinarith

private theorem norm_stripPoint_ge (hr0 : 0<r) {η : ℝ} (hη : 0<η)
    (b : Bool) (t : unitInterval) (v : Transverse r) : r≤‖stripPoint r η b t v‖ := by
  have h := norm_stripPoint_sq hr0 η b t v
  have hpos := chord_pos hr0 v
  have ht := t.property.1
  have hprod : 0≤2*halfChord r v*η*(t:ℝ) := by positivity
  nlinarith [sq_nonneg (η*(t:ℝ)),norm_nonneg (stripPoint r η b t v)]

private theorem norm_stripPoint_le (hr0 : 0<r) {η : ℝ} (hη : 0<η)
    (b : Bool) (t : unitInterval) (v : Transverse r) : ‖stripPoint r η b t v‖≤r+η := by
  have he : stripPoint r η b t v=stripPoint r η b 0 v+
      (((if b then 1 else -1)*η*(t:ℝ):ℝ):Plane) := by
    cases b <;> apply Complex.ext <;> simp [stripPoint,add_comm]
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_stripPoint_zero hr0,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul]
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte,abs_one,abs_neg,one_mul]
    <;> rw [abs_of_pos hη,abs_of_nonneg t.property.1]
    <;> nlinarith [t.property.2]

private theorem injective_stripPoint (hr0 : 0<r) {η : ℝ} (hη : 0<η) :
    Function.Injective (fun p : Bool×unitInterval×Transverse r => stripPoint r η p.1 p.2.1 p.2.2) := by
  rintro ⟨b,t,v⟩ ⟨c,u,w⟩ he
  have hv : v=w := Subtype.ext (congrArg Complex.im he)
  subst w
  have hre := congrArg Complex.re he
  change (if b then 1 else -1)*(halfChord r v+η*(t:ℝ))=
    (if c then 1 else -1)*(halfChord r v+η*(u:ℝ)) at hre
  have hpos := chord_pos hr0 v
  have ht := t.property
  have hu := u.property
  have hmulT : 0≤η*(t:ℝ) := mul_nonneg hη.le ht.1
  have hmulU : 0≤η*(u:ℝ) := mul_nonneg hη.le hu.1
  have hb : b=c := by
    cases b <;> cases c <;> try rfl
    all_goals simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hre
    all_goals nlinarith
  subst c
  have htu : t=u := by
    apply Subtype.ext
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hre <;> nlinarith
  subst u
  rfl

private theorem continuous_stripPoint (r η : ℝ) (b : Bool) :
    Continuous (fun p : unitInterval×Transverse r => stripPoint r η b p.1 p.2) := by
  have hc : Continuous (fun v : Transverse r => halfChord r v) := by
    unfold halfChord
    fun_prop
  have h1 : Continuous (fun p : unitInterval×Transverse r =>
    (((if b then 1 else -1)*(halfChord r p.2+η*(p.1:ℝ)):ℝ):Plane)+
      ((p.2:ℝ):Plane)*Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((hc.comp continuous_snd).add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))))).add
      ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_snd)).mul_const Complex.I)
  convert h1 using 1
  ext p
  apply Complex.ext <;> simp [stripPoint]

/-- Fixed positive collar width, derived from the actual protected extension. -/
def collarWidth (negative : Bool) (r : ℝ) := (min (ExplicitProtectedTube.radius negative) GeneratorOutsideRibbon.radius-r)/4

private theorem collarWidth_pos (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r<GeneratorOutsideRibbon.radius) :
    0<collarWidth negative r := by unfold collarWidth; exact div_pos (sub_pos.mpr (lt_min hr hstrip)) (by norm_num)

private theorem collarWidth_bound (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    r+collarWidth negative r<ExplicitProtectedTube.radius negative := by
  unfold collarWidth
  have := min_le_left (ExplicitProtectedTube.radius negative) GeneratorOutsideRibbon.radius
  linarith

def edge (hr0 : 0<r) (b : Bool) (v : Transverse r) : closedBall (0:Plane) r :=
  ⟨stripPoint r 0 b 0 v,mem_closedBall_zero_iff.mpr (norm_stripPoint_zero hr0 0 b v).le⟩

private theorem edge_eq_strip (hr0 : 0<r) (η : ℝ) (b : Bool) (v : Transverse r) :
    (edge hr0 b v:Plane)=stripPoint r η b 0 v := by simp [edge,stripPoint]

private theorem continuous_edge (hr0 : 0<r) (b : Bool) : Continuous (edge hr0 b) :=
  ((continuous_stripPoint r 0 b).comp (continuous_const.prodMk continuous_id)).subtype_mk _

private theorem edge_zero (hr0 : 0<r) (b : Bool) :
    edge hr0 b ⟨0,by constructor <;> linarith⟩=GeneratorCompression.endNormal hr0 b := by
  apply Subtype.ext
  have hc : halfChord r (⟨0,by constructor <;> linarith⟩ : Transverse r)=r := by
    simp only [halfChord,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
    rw [show r*r=r^2 by ring,Real.sqrt_sq hr0.le]
  cases b <;> apply Complex.ext <;> simp [edge,stripPoint,hc,GeneratorCompression.endNormal]

/-- Both WHOLE original child caps vary along the ORIGINAL normal circle. -/
def capProduct (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    C(Bool×HandleDisk×Transverse r,Filled negative hr) where
  toFun p := adjunctionCell (handleAttach r) (restrictedTube negative hr)
    (p.2.1,edge hr0 p.1 p.2.2)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    exact (continuous_adjunctionCell _ _).comp
      (continuous_fst.prodMk ((continuous_edge hr0 b).comp continuous_snd))

theorem isClosedEmbedding_capProduct (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) : IsClosedEmbedding (capProduct negative hr hr0) := by
  apply (capProduct negative hr hr0).continuous.isClosedEmbedding
  intro p q h
  have hi : Function.Injective (restrictedTube negative hr) := by
    intro a b hab
    have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext hab)
    exact Prod.ext (congrArg (fun c : ExplicitProtectedTube.SolidTorus negative => c.1) he) (Subtype.ext (congrArg (fun c=>(c.2:Plane)) he))
  have he := Manifold.Attachment.adjunctionCell_injective (handleAttach r)
    (restrictedTube negative hr) hi h
  have hx := congrArg Prod.fst he
  have hw := congrArg (fun c=>(c.2:Plane)) he
  rw [edge_eq_strip hr0 (1:ℝ),edge_eq_strip hr0 (1:ℝ)] at hw
  have hpq := @injective_stripPoint r hr0 1 (by norm_num)
    (p.1,0,p.2.2) (q.1,0,q.2.2) hw
  exact Prod.ext (congrArg (fun c : Bool×unitInterval×Transverse r => c.1) hpq)
    (Prod.ext hx (congrArg (fun c : Bool×unitInterval×Transverse r => c.2.2) hpq))

theorem capProduct_middle (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (p : CapSource) :
    capProduct negative hr hr0 (p.1,p.2,⟨0,by constructor <;> linarith⟩)=capMap negative hr hr0 p := by
  change adjunctionCell _ _ (_,edge hr0 _ _)=_
  rw [edge_zero]
  rfl

theorem capProduct_mem_sphere (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (p : Bool×HandleDisk×Transverse r) :
    (cancellationBall negative hr0 hr (capProduct negative hr hr0 p):E4)∈sphere 0 1 := by
  apply (bidiskBall_mem_sphere_iff hr0 _).mpr
  right
  change ‖(edge hr0 p.1 p.2.2:Plane)‖=r
  exact norm_stripPoint_zero hr0 0 _ _

/-! Immediate consumer: put the outward parent half of the seam collar in
S3. This is the same boundary/interior argument as the old kept-surface
proof, now with its actual geometric assumptions and without a page premise. -/
private theorem interior_annular (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative)
    (p : ReferenceCancellation.Annulus × ReferenceCancellation.NormalDisk r)
    (ht0 : 0<(p.1.2:ℝ)) (ht1 : (p.1.2:ℝ)<1) (hw : ‖(p.2:Plane)‖<r) :
    StandardKirbyReference.realCoordinates (annularValue p)∈interior (range (parentEuclidean negative hr0 hr)) := by
  let O : Set (Plane × Plane) := {z | 1<‖z.1‖ ∧ ‖z.1‖<2 ∧ ‖z.2‖<r}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hsub : StandardKirbyReference.realCoordinates '' O ⊆ range (parentEuclidean negative hr0 hr) := by
    rintro y ⟨z,hz,rfl⟩
    have hz0 : 0<‖z.1‖ := zero_lt_one.trans hz.1
    let θ : Circle := FramingInvariant.phase z.1 (norm_pos_iff.mp hz0)
    let t : unitInterval := ⟨2-‖z.1‖,by constructor <;> linarith [hz.1,hz.2.1]⟩
    let w : ReferenceCancellation.NormalDisk r := ⟨z.2,mem_closedBall_zero_iff.mpr hz.2.2.le⟩
    refine ⟨(parentCoordinates negative hr0 hr).symm ((θ,t),w),?_⟩
    change StandardKirbyReference.realCoordinates (annularValue
      (parentCoordinates negative hr0 hr ((parentCoordinates negative hr0 hr).symm _))) = _
    rw [Homeomorph.apply_symm_apply]
    apply congrArg StandardKirbyReference.realCoordinates
    change ((((2-(2-‖z.1‖):ℝ):Plane))*(z.1/(‖z.1‖:Plane)),z.2)=(z.1,z.2)
    refine Prod.ext ?_ rfl
    rw [show (2-(2-‖z.1‖):ℝ)=‖z.1‖ by ring]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz0.ne')
  apply interior_maximal hsub (StandardKirbyReference.realCoordinates.isOpenMap _ hO)
  refine ⟨annularValue p,?_,rfl⟩
  change 1<‖(annularValue p).1‖ ∧ ‖(annularValue p).1‖<2 ∧ ‖(p.2:Plane)‖<r
  rw [annular_norm]
  exact ⟨by linarith,by linarith,hw⟩

theorem parent_mem_sphere_of_not_openTube (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (x : BoundarySpace negative)
    (hx : x∉range (openTube negative hr)) :
    (cancellationBall negative hr0 hr
      (adjunctionLower (i:=handleAttach r) (restrictedTube negative hr) x.val):E4)∈sphere 0 1 := by
  let q := parentCoordinates negative hr0 hr x.val
  have hb : (q.1.2:ℝ)=0 ∨ ‖(q.2:Plane)‖=r := by
    by_cases hw : ‖(q.2:Plane)‖=r
    · exact Or.inr hw
    have hwlt : ‖(q.2:Plane)‖<r := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.2.property) hw
    by_cases ht : (q.1.2:ℝ)=0
    · exact Or.inl ht
    have ht0 : 0<(q.1.2:ℝ) := lt_of_le_of_ne q.1.2.property.1 (Ne.symm ht)
    have ht1 : (q.1.2:ℝ)<1 := by
      by_contra h
      have he : q.1.2=1 := Subtype.ext (le_antisymm q.1.2.property.2 (le_of_not_gt h))
      let θ := SingleKinkCancellation.angleShift.symm (FiniteOuterTorusTwist.phaseCoordinate.symm q.1.1)
      have hxe : restrictedTube negative hr (θ,q.2)=x.val := by
        apply (parentCoordinates negative hr0 hr).injective
        rw [parentCoordinates_tube]
        dsimp only [θ]
        rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
        exact Prod.ext (Prod.ext rfl he.symm) rfl
      exact hx ⟨(θ,⟨q.2,mem_ball_zero_iff.mpr hwlt⟩),Subtype.ext hxe⟩
    exact (physical_boundary_not_interior negative
      (isClosedEmbedding_parentEuclidean negative hr0 hr).isEmbedding x.property
      (interior_annular negative hr0 hr q ht0 ht1 hwlt)).elim
  apply (bidiskBall_mem_sphere_iff hr0 _).mpr
  have hv := cancellation_parent_value negative hr0 hr x.val
  rcases hb with h|h
  · left
    exact (congrArg (fun p : Plane×Plane=>‖p.1‖) hv).trans (by
      change ‖(annularValue q).1‖=2
      rw [annular_norm,h]
      norm_num)
  · right
    exact (congrArg (fun p : Plane×Plane=>‖p.2‖) hv).trans h

abbrev CollarSource (r : ℝ) := Bool×(loopCircle×unitInterval)×Transverse r

def extendedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    C(CollarSource r,BoundarySpace negative) where
  toFun p := ExplicitProtectedTube.tube negative (p.2.1.1,⟨stripPoint r (collarWidth negative r) p.1 p.2.1.2 p.2.2,
    mem_closedBall_zero_iff.mpr ((norm_stripPoint_le hr0 (collarWidth_pos negative hr hstrip) _ _ _).trans
      (collarWidth_bound negative hr).le)⟩)
  continuous_toFun := by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    exact (ExplicitProtectedTube.tube negative).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_stripPoint r (collarWidth negative r) b).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).subtype_mk _))

private theorem extendedTube_not_openTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (p : CollarSource r) : extendedTube negative hr hr0 hstrip p∉range (openTube negative hr) := by
  rintro ⟨q,hq⟩
  have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective hq
  have hn := congrArg (fun a : ExplicitProtectedTube.SolidTorus negative => (a.2:Plane)) he
  have hlt := mem_ball_zero_iff.mp q.2.property
  change (q.2:Plane)=stripPoint r (collarWidth negative r) p.1 p.2.1.2 p.2.2 at hn
  rw [hn] at hlt
  exact (not_lt_of_ge (norm_stripPoint_ge hr0 (collarWidth_pos negative hr hstrip) _ _ _)) hlt

def parentCollar (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) :
    C(CollarSource r,Filled negative hr) :=
  ⟨fun p => adjunctionLower (i:=handleAttach r) (restrictedTube negative hr)
      (extendedTube negative hr hr0 hstrip p).val,
    (continuous_adjunctionLower _ _).comp (continuous_subtype_val.comp (extendedTube negative hr hr0 hstrip).continuous)⟩

theorem parentCollar_mem_sphere (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (p : CollarSource r) :
    (cancellationBall negative hr0 hr (parentCollar negative hr hr0 hstrip p):E4)∈sphere 0 1 :=
  parent_mem_sphere_of_not_openTube negative hr0 hr _ (extendedTube_not_openTube negative hr hr0 hstrip p)

/-- Exact complete seam equation, for EVERY transverse parameter and longitude. -/
theorem capProduct_parentCollar_seam (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r<GeneratorOutsideRibbon.radius) (b : Bool) (θ : loopCircle) (v : Transverse r) :
    capProduct negative hr hr0 (b,(handleAttach r (θ,edge hr0 b v)).1,v)=
      parentCollar negative hr hr0 hstrip (b,(θ,0),v) := by
  change adjunctionCell (handleAttach r) (restrictedTube negative hr)
    (handleAttach r (θ,edge hr0 b v))=_
  rw [adjunction_coherence]
  congr 1
  apply congrArg (fun p => (ExplicitProtectedTube.tube negative p).val)
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    exact edge_eq_strip hr0 (collarWidth negative r) b v

end Poincare4D.Round6ActualCapNeighborhood
