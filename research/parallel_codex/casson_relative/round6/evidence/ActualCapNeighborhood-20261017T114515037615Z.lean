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
    cases b <;> apply Complex.ext <;> simp [stripPoint] <;> ring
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
  change Continuous (fun p : unitInterval×Transverse r =>
    (((if b then 1 else -1)*(halfChord r p.2+η*(p.1:ℝ)):ℝ):Plane)+
      ((p.2:ℝ):Plane)*Complex.I)
  apply Continuous.add
  · exact Complex.continuous_ofReal.comp (continuous_const.mul
      ((hc.comp continuous_snd).add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))))
  · exact (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd)).mul_const Complex.I

/-
  constructor
  · change Continuous (fun p : unitInterval×Transverse r =>
      (if b then (1:ℝ) else -1)*(halfChord r p.2+η*(p.1:ℝ)))
    exact continuous_const.mul ((hc.comp continuous_snd).add
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  · exact continuous_subtype_val.comp continuous_snd

-/

/-- Fixed positive collar width, derived from the actual protected extension. -/
def collarWidth (negative : Bool) (r : ℝ) := (ExplicitProtectedTube.radius negative-r)/4

private theorem collarWidth_pos (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    0<collarWidth negative r := by unfold collarWidth; linarith

private theorem collarWidth_bound (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    r+collarWidth negative r<ExplicitProtectedTube.radius negative := by unfold collarWidth; linarith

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
  exact Prod.ext (congrArg Prod.fst hpq) (Prod.ext hx (congrArg (fun c=>c.2.2) hpq))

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

end Poincare4D.Round6ActualCapNeighborhood
