import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCentralCompression

/-! The full central disk is embedded in the ORIGINAL capped compression.
The cross fibers below use the entire original periodic tube, including
both port endpoints; no piecewise range agreement is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCentralEmbedding
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorAnnulusCut GeneratorLocalCutBoundary GeneratorCentralCompression
variable {r : ℝ}

theorem capAttach_half (b : Bool) (t : unitInterval) :
    GeneratorCompression.capAttach (b,(((t:ℝ)/2:ℝ):loopCircle))=capAttach (b,t) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (AddCircle.homeomorphCircle one_ne_zero ((((t:ℝ)/2:ℝ):loopCircle)):Plane)=Circle.exp (Real.pi*(t:ℝ))
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    congr 2
    ring

theorem injective_localKeptInclusion (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (localKeptInclusion negative hr) := by
  intro p q he
  apply Subtype.ext
  apply (isClosedEmbedding_annulusInclusion negative).injective
  exact congrArg Subtype.val he

/-- The WHOLE local preimage of an original seam loop is its local-time
half. This includes t=0 and t=1 and excludes the outside return arc. -/
theorem local_eq_keptAttach_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : LocalKept negative hr) (b : Bool) (θ : loopCircle) :
    localKeptInclusion negative hr p=GeneratorCompression.keptAttach negative hr hr0 hstrip (b,θ) ↔
      ∃t : unitInterval,p=localSeam negative hr0 hr b t∧θ=(((t:ℝ)/2:ℝ):loopCircle) := by
  constructor
  · intro he
    let w := GeneratorCompression.endNormal hr0 b
    have hn : ‖(w:Plane)‖=r := GeneratorCompression.norm_endNormal hr0 b
    have hre : |(w:Plane).re|=r := by
      cases b <;> simp [w,GeneratorCompression.endNormal,abs_of_pos hr0]
    have him : (w:Plane).im=0 := by cases b <;> simp [w,GeneratorCompression.endNormal]
    have hwidth : |(w:Plane).re|<BoundaryPeriodicFamily.width := by
      rw [hre]
      exact hr.trans (ExplicitProtectedTube.radius_lt_width negative)
    let a : BoundaryPeriodicFamily.Transverse := (⟨(w:Plane).re,abs_lt.mp hwidth⟩,(w:Plane).im)
    have hactual : BoundaryPeriodicFamily.periodicFamily negative (θ,a)=annulusInclusion negative p.val := by
      exact (congrArg Subtype.val he).symm
    have hlocal : (BoundaryPeriodicFamily.periodicFamily negative (θ,a):Space negative)∈range (localInclusion negative) :=
      ⟨(GeneratorCompressionDisk.annulusMap negative p.val).val,congrArg Subtype.val hactual.symm⟩
    obtain ⟨t,ht⟩ := periodic_local_witness negative θ a (by change |(w:Plane).re|≤_; rw [hre]; exact hstrip) hlocal
    let w' : closedBall (0:Plane) (ExplicitProtectedTube.radius negative) :=
      Set.inclusion (closedBall_subset_closedBall hr.le) w
    have htube : ExplicitProtectedTube.tube negative (((((t:ℝ)/2:ℝ):loopCircle)),w')=
        ExplicitProtectedTube.tube negative (θ,w') := by
      change BoundaryPeriodicFamily.periodicFamily negative (((((t:ℝ)/2:ℝ):loopCircle)),a)=
        BoundaryPeriodicFamily.periodicFamily negative (θ,a)
      rw [BoundaryPeriodicSeamInjectivity.periodicFamily_local_time]
      exact ht
    have hθ : ((((t:ℝ)/2:ℝ):loopCircle))=θ := congrArg Prod.fst
      ((ExplicitProtectedTube.isClosedEmbedding_tube negative).injective htube)
    refine ⟨t,?_,hθ.symm⟩
    apply injective_localKeptInclusion negative hr
    rw [localKeptInclusion_localSeam,hθ]
    exact he
  · rintro ⟨t,rfl,rfl⟩
    exact localKeptInclusion_localSeam negative hr0 hr hstrip b t

def localMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(LocalKept negative hr,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  ⟨fun p=>adjunctionLower (i:=GeneratorCompression.capAttach)
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) (localKeptInclusion negative hr p),
    (continuous_adjunctionLower _ _).comp (localKeptInclusion negative hr).continuous⟩

def capsMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(Caps,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  ⟨adjunctionCell GeneratorCompression.capAttach (GeneratorCompression.keptAttach negative hr hr0 hstrip),
    continuous_adjunctionCell _ _⟩

theorem coherence (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (a : Seams) :
    localMap negative hr0 hr hstrip (localAttach negative hr0 hr a)=
      capsMap negative hr0 hr hstrip (capAttach a) := by
  rw [show localAttach negative hr0 hr a=localSeam negative hr0 hr a.1 a.2 from rfl]
  change adjunctionLower (i:=GeneratorCompression.capAttach) _ (localKeptInclusion negative hr _) = _
  rw [localKeptInclusion_localSeam,←capAttach_half]
  exact (adjunction_coherence GeneratorCompression.capAttach
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) (a.1,(((a.2:ℝ)/2:ℝ):loopCircle))).symm

private theorem injective_keptAttach (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Injective (GeneratorCompression.keptAttach negative hr hr0 hstrip) := by
  intro a b he
  have hp := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (congrArg Subtype.val he)
  have hθ := congrArg Prod.fst hp
  have hw := congrArg (fun q=> (q.2:Plane).re) hp
  have hw' : (if a.1 then r else -r)=(if b.1 then r else -r) := by
    simpa only [GeneratorCompression.endNormal,Set.inclusion,Complex.ofReal_re] using hw
  have hab : a.1=b.1 := by
    cases ha : a.1 <;> cases hb : b.1 <;> try rfl
    · simp only [ha,hb,Bool.false_eq_true,↓reduceIte] at hw'; linarith
    · simp only [ha,hb,Bool.false_eq_true,↓reduceIte] at hw'; linarith
  exact Prod.ext hab hθ

private theorem injective_capAttach : Function.Injective GeneratorCompression.capAttach := by
  intro a b he
  apply Prod.ext
  · exact congrArg (fun p : GeneratorCompression.CapSource=>p.1) he
  · apply (AddCircle.homeomorphCircle one_ne_zero).injective
    apply Subtype.ext
    exact congrArg (fun p : GeneratorCompression.CapSource=>(p.2:Plane)) he

theorem injective_localMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Injective (localMap negative hr0 hr hstrip) := by
  intro p q he
  exact injective_localKeptInclusion negative hr
    (Manifold.Attachment.adjunctionLower_injective GeneratorCompression.capAttach
      (GeneratorCompression.keptAttach negative hr hr0 hstrip) injective_capAttach he)

theorem injective_capsMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Injective (capsMap negative hr0 hr hstrip) :=
  Manifold.Attachment.adjunctionCell_injective GeneratorCompression.capAttach
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) (injective_keptAttach negative hr0 hr hstrip)

theorem local_eq_caps_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : LocalKept negative hr) (q : Caps) :
    localMap negative hr0 hr hstrip p=capsMap negative hr0 hr hstrip q ↔
      ∃a : Seams,localAttach negative hr0 hr a=p∧capAttach a=q := by
  constructor
  · intro he
    obtain ⟨a,ha,hp⟩ := (adjunction_cell_eq_lower_iff GeneratorCompression.capAttach
      (GeneratorCompression.keptAttach negative hr hr0 hstrip) (injective_keptAttach negative hr0 hr hstrip)
      q (localKeptInclusion negative hr p)).mp he.symm
    obtain ⟨t,hpt,hθ⟩ := (local_eq_keptAttach_iff negative hr0 hr hstrip p a.1 a.2).mp hp.symm
    refine ⟨(a.1,t),hpt.symm,?_⟩
    rw [←capAttach_half,←hθ]
    exact ha
  · rintro ⟨a,rfl,rfl⟩
    exact coherence negative hr0 hr hstrip a

private def representatives (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    LocalKept negative hr ⊕ Caps → GeneratorCompression.Compression negative hr hr0 hstrip :=
  Sum.elim (localMap negative hr0 hr hstrip) (capsMap negative hr0 hr hstrip)

private theorem representatives_rel (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p q : LocalKept negative hr ⊕ Caps) (he : adjunctionRel (localAttach negative hr0 hr) capAttach p q) :
    representatives negative hr0 hr hstrip p=representatives negative hr0 hr hstrip q := by
  rcases he with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact coherence negative hr0 hr hstrip a
  · exact (coherence negative hr0 hr hstrip a).symm

def centralInclusion (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(Central negative hr0 hr,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  ⟨Quot.lift (representatives negative hr0 hr hstrip) (representatives_rel negative hr0 hr hstrip),
    continuous_adjunction_lift _ _ _ ((localMap negative hr0 hr hstrip).continuous.sumElim
      (capsMap negative hr0 hr hstrip).continuous)⟩

theorem injective_centralInclusion (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Injective (centralInclusion negative hr0 hr hstrip) := by
  intro p q he
  induction p using Quot.ind with
  | mk p =>
    induction q using Quot.ind with
    | mk q =>
      cases p with
      | inl p =>
        cases q with
        | inl q =>
          exact congrArg (adjunctionCell (localAttach negative hr0 hr) capAttach)
            (injective_localMap negative hr0 hr hstrip he)
        | inr q =>
          obtain ⟨a,ha,hq⟩ := (local_eq_caps_iff negative hr0 hr hstrip p q).mp he
          exact Quot.sound ⟨a,Or.inl ⟨congrArg Sum.inl ha.symm,congrArg Sum.inr hq.symm⟩⟩
      | inr p =>
        cases q with
        | inl q =>
          obtain ⟨a,ha,hp⟩ := (local_eq_caps_iff negative hr0 hr hstrip q p).mp he.symm
          exact Quot.sound ⟨a,Or.inr ⟨congrArg Sum.inl ha.symm,congrArg Sum.inr hp.symm⟩⟩
        | inr q =>
          exact congrArg (adjunctionLower (i:=localAttach negative hr0 hr) capAttach)
            (injective_capsMap negative hr0 hr hstrip he)

/-- A complete actual disk, with both caps, inside the original source. -/
def centralDisk (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(unitInterval×unitInterval,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  (centralInclusion negative hr0 hr hstrip).comp
    ⟨(centralSquare negative hr0 hr hstrip).symm,(centralSquare negative hr0 hr hstrip).symm.continuous⟩



instance compactCentral (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : CompactSpace (Central negative hr0 hr) :=
  (isQuotientMap_adjunctionMk (localAttach negative hr0 hr) capAttach).surjective.compactSpace
    (continuous_adjunctionMk _ _)

instance t2Compression (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    T2Space (GeneratorCompression.Compression negative hr hr0 hstrip) :=
  (GeneratorCompression.isClosedEmbedding_compressionMap negative hr hr0 hstrip).isEmbedding.t2Space

theorem isClosedEmbedding_centralInclusion (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (centralInclusion negative hr0 hr hstrip) :=
  (centralInclusion negative hr0 hr hstrip).continuous.isClosedEmbedding
    (injective_centralInclusion negative hr0 hr hstrip)

theorem isClosedEmbedding_centralDisk (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (centralDisk negative hr0 hr hstrip) :=
  (isClosedEmbedding_centralInclusion negative hr0 hr hstrip).comp
    (centralSquare negative hr0 hr hstrip).symm.isClosedEmbedding

theorem range_centralDisk (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    range (centralDisk negative hr0 hr hstrip)=range (localMap negative hr0 hr hstrip)∪range (capsMap negative hr0 hr hstrip) := by
  change range ((centralInclusion negative hr0 hr hstrip)∘(centralSquare negative hr0 hr hstrip).symm)=_
  rw [range_comp,(centralSquare negative hr0 hr hstrip).symm.surjective.range_eq,image_univ]
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    induction q using Quot.ind with
    | mk q => cases q with
      | inl q => exact Or.inl (mem_range_self q)
      | inr q => exact Or.inr (mem_range_self q)
  · rintro (⟨q,rfl⟩|⟨q,rfl⟩)
    · exact ⟨adjunctionCell (localAttach negative hr0 hr) capAttach q,rfl⟩
    · exact ⟨adjunctionLower (i:=localAttach negative hr0 hr) capAttach q,rfl⟩
end Poincare4D.CoreFramedTubeBridge.GeneratorCentralEmbedding
