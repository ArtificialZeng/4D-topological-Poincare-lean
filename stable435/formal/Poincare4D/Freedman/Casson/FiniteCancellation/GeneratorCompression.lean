import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorSeifertSurface
import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph

/-! The ACTUAL cut surface and the two ACTUAL zero-child caps. No disk
recognition is an input. This is being constructed as a compact adjunction
with exact whole seam fibers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompression
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorRadiusChange GeneratorSeifertSurface
variable {r : ℝ}

def openTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (p : loopCircle × ball (0 : Plane) r) : BoundarySpace negative :=
  ExplicitProtectedTube.interiorTube negative
    (p.1,Set.inclusion (ball_subset_ball hr.le) p.2)

theorem isOpenEmbedding_openTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsOpenEmbedding (openTube negative hr) := by
  have hi : IsOpenEmbedding
      (Set.inclusion (ball_subset_ball hr.le) : ball (0 : Plane) r → ball (0 : Plane) (ExplicitProtectedTube.radius negative)) :=
    .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal isOpen_ball.isOpenEmbedding_subtypeVal
  exact (ExplicitProtectedTube.isOpenEmbedding_interiorTube negative).comp (IsOpenEmbedding.id.prodMap hi)

/-- Remove the actual open solid-torus trace from the actual closed
marked surface. Its two retained seam circles are not removed. -/
def keptSet (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : Set (BoundarySpace negative) :=
  {p | (p : Space negative)∈markedSurfaceSet negative} \ range (openTube negative hr)

abbrev KeptSurface (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) := keptSet negative hr

private theorem isClosed_keptSet (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsClosed (keptSet negative hr) :=
  (((isCompact_markedSurfaceSet negative).isClosed).preimage continuous_subtype_val).inter
    (isOpenEmbedding_openTube negative hr).isOpen_range.isClosed_compl

instance instCompactKeptSurface (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    CompactSpace (KeptSurface negative hr) := isCompact_iff_compactSpace.mp (isClosed_keptSet negative hr).isCompact

def endNormal (hr0 : 0<r) (b : Bool) : closedBall (0 : Plane) r :=
  ⟨((if b then r else -r : ℝ) : Plane),by
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    cases b <;> simp [abs_of_pos hr0]⟩

theorem norm_endNormal (hr0 : 0<r) (b : Bool) : ‖(endNormal hr0 b : Plane)‖=r := by
  cases b <;> simp [endNormal,Complex.norm_real,abs_of_pos hr0]

private theorem endNormal_injective (hr0 : 0<r) : Function.Injective (endNormal hr0) := by
  intro b c h
  have he := congrArg (fun w : closedBall (0 : Plane) r => (w : Plane).re) h
  cases b <;> cases c <;> simp [endNormal] at he ⊢ <;> linarith

/-- The complete closed seam loops at the two real-normal endpoints. -/
def keptAttach (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (a : Bool × loopCircle) : KeptSurface negative hr :=
  ⟨⟨restrictedTube negative hr (a.2,endNormal hr0 a.1),
    (ExplicitProtectedTube.tube negative
      (a.2,Set.inclusion (closedBall_subset_closedBall hr.le) (endNormal hr0 a.1))).property⟩,
    (restrictedTube_mem_markedSurfaceSet_iff negative hr hstrip _).mpr (by simp [endNormal]),by
      rintro ⟨q,hq⟩
      have he := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective hq
      have hn : (q.2 : Plane)=(endNormal hr0 a.1 : Plane) := congrArg (fun p => (p.2 : Plane)) he
      have hlt := mem_ball_zero_iff.mp q.2.property
      rw [hn,norm_endNormal] at hlt
      exact (lt_irrefl r) hlt⟩

private theorem continuous_keptAttach (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Continuous (keptAttach negative hr hr0 hstrip) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  let w : closedBall (0 : Plane) (ExplicitProtectedTube.radius negative) :=
    Set.inclusion (closedBall_subset_closedBall hr.le) (endNormal hr0 b)
  change Continuous (fun θ : loopCircle => (ExplicitProtectedTube.tube negative (θ,w) : Space negative))
  exact continuous_subtype_val.comp ((ExplicitProtectedTube.tube negative).continuous.comp
    (continuous_id.prodMk continuous_const))

abbrev CapSource := Bool × HandleDisk

def capAttach (a : Bool × loopCircle) : CapSource :=
  (a.1,⟨(AddCircle.homeomorphCircle one_ne_zero a.2 : Circle),by simp⟩)


private theorem injective_handleAttach (r : ℝ) : Function.Injective (handleAttach r) := by
  intro p q h
  have hθ : p.1=q.1 := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    apply Subtype.ext
    exact congrArg (fun p : HandleDisk × closedBall (0 : Plane) r => (p.1 : Plane)) h
  exact Prod.ext hθ (congrArg (fun x : HandleDisk × closedBall (0 : Plane) r => x.2) h)

private theorem continuous_handleAttach (r : ℝ) : Continuous (handleAttach r) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous).comp continuous_fst
  · exact continuous_snd

private theorem injective_restrictedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (restrictedTube negative hr) := by
  intro p q h
  have hh := (ExplicitProtectedTube.isClosedEmbedding_tube negative).injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus negative => p.1) hh)
    (Subtype.ext (congrArg (fun p : ExplicitProtectedTube.SolidTorus negative => (p.2 : Plane)) hh))

private theorem continuous_restrictedTube (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Continuous (restrictedTube negative hr) :=
  continuous_subtype_val.comp ((ExplicitProtectedTube.tube negative).continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))

instance instT2Filled (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : T2Space (Filled negative hr) :=
  Manifold.Attachment.adjunction_t2Space (handleAttach r) (restrictedTube negative hr)
    (injective_handleAttach r) (injective_restrictedTube negative hr)
    (continuous_handleAttach r) (continuous_restrictedTube negative hr)

def capMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    C(CapSource,Filled negative hr) :=
  ⟨fun p => adjunctionCell (handleAttach r) (restrictedTube negative hr) (p.2,endNormal hr0 p.1),
    (continuous_adjunctionCell _ _).comp (continuous_snd.prodMk
      ((show Continuous (endNormal hr0) from continuous_of_discreteTopology).comp continuous_fst))⟩

def keptMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) : C(KeptSurface negative hr,Filled negative hr) :=
  ⟨fun p => adjunctionLower (i := handleAttach r) (restrictedTube negative hr) p.val.val,
    (continuous_adjunctionLower _ _).comp (continuous_subtype_val.comp continuous_subtype_val)⟩

private theorem injective_capMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    Function.Injective (capMap negative hr hr0) := by
  intro p q h
  have hh := Manifold.Attachment.adjunctionCell_injective (handleAttach r) (restrictedTube negative hr)
    (injective_restrictedTube negative hr) h
  exact Prod.ext (endNormal_injective hr0 (congrArg Prod.snd hh)) (congrArg Prod.fst hh)

private theorem injective_keptMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (keptMap negative hr) := by
  intro p q h
  apply Subtype.ext
  apply Subtype.ext
  exact Manifold.Attachment.adjunctionLower_injective (handleAttach r) (restrictedTube negative hr)
    (injective_handleAttach r) h

/-- Every point of each attaching circle has the exact original quotient
coherence equation, with unchanged circle parameter and real normal end. -/
theorem cap_kept_coherence (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (a : Bool × loopCircle) :
    capMap negative hr hr0 (capAttach a) = keptMap negative hr (keptAttach negative hr hr0 hstrip a) :=
  adjunction_coherence (handleAttach r) (restrictedTube negative hr) (a.2,endNormal hr0 a.1)

/-- Full cross-fiber classification, not just equality on the seams. -/
theorem cap_eq_kept_iff (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (p : CapSource) (q : KeptSurface negative hr) :
    capMap negative hr hr0 p = keptMap negative hr q ↔
      ∃a : Bool × loopCircle,capAttach a=p ∧ keptAttach negative hr hr0 hstrip a=q := by
  constructor
  · intro h
    obtain ⟨a,ha,hq⟩ := (adjunction_cell_eq_lower_iff (handleAttach r) (restrictedTube negative hr)
      (injective_restrictedTube negative hr) (p.2,endNormal hr0 p.1) q.val.val).mp h
    have hnormal : a.2=endNormal hr0 p.1 := congrArg Prod.snd ha
    refine ⟨(p.1,a.1),Prod.ext rfl (congrArg Prod.fst ha),?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change restrictedTube negative hr (a.1,endNormal hr0 p.1) = q.val.val
    have he : a=(a.1,endNormal hr0 p.1) := Prod.ext rfl hnormal
    exact (congrArg (restrictedTube negative hr) he.symm).trans hq
  · rintro ⟨a,rfl,rfl⟩
    exact cap_kept_coherence negative hr hr0 hstrip a

abbrev Compression (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) :=
  AdjunctionSpace capAttach (keptAttach negative hr hr0 hstrip)

instance instCompactCompression (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) : CompactSpace (Compression negative hr hr0 hstrip) :=
  (isQuotientMap_adjunctionMk capAttach (keptAttach negative hr hr0 hstrip)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

private def representativeMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) (hr0 : 0<r) :
    CapSource ⊕ KeptSurface negative hr → Filled negative hr :=
  Sum.elim (capMap negative hr hr0) (keptMap negative hr)

private theorem representativeMap_rel (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (x y : CapSource ⊕ KeptSurface negative hr)
    (h : adjunctionRel capAttach (keptAttach negative hr hr0 hstrip) x y) :
    representativeMap negative hr hr0 x=representativeMap negative hr hr0 y := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact cap_kept_coherence negative hr hr0 hstrip a
  · exact (cap_kept_coherence negative hr hr0 hstrip a).symm

/-- The complete compact capped-compression source maps to the SAME actual
filled space. Disk recognition is deliberately not hidden in its type. -/
def compressionMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(Compression negative hr hr0 hstrip,Filled negative hr) :=
  ⟨Quot.lift (representativeMap negative hr hr0) (representativeMap_rel negative hr hr0 hstrip),
    continuous_adjunction_lift capAttach (keptAttach negative hr hr0 hstrip)
      (representativeMap_rel negative hr hr0 hstrip)
      ((capMap negative hr hr0).continuous.sumElim (keptMap negative hr).continuous)⟩

/-- Exact whole-source fibers prove a genuine embedding of the capped
compression. This does NOT yet say its source is a disk. -/
theorem isClosedEmbedding_compressionMap (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (compressionMap negative hr hr0 hstrip) := by
  apply (compressionMap negative hr hr0 hstrip).continuous.isClosedEmbedding
  intro p q h
  induction p using Quot.ind with
  | mk p =>
    induction q using Quot.ind with
    | mk q =>
      cases p with
      | inl p =>
        cases q with
        | inl q =>
          exact congrArg (adjunctionCell capAttach (keptAttach negative hr hr0 hstrip))
            (injective_capMap negative hr hr0 h)
        | inr q =>
          obtain ⟨a,ha,hq⟩ := (cap_eq_kept_iff negative hr hr0 hstrip p q).mp h
          exact Quot.sound ⟨a,Or.inl ⟨congrArg Sum.inl ha.symm,congrArg Sum.inr hq.symm⟩⟩
      | inr p =>
        cases q with
        | inl q =>
          obtain ⟨a,ha,hp⟩ := (cap_eq_kept_iff negative hr hr0 hstrip q p).mp h.symm
          exact Quot.sound ⟨a,Or.inr ⟨congrArg Sum.inl ha.symm,congrArg Sum.inr hp.symm⟩⟩
        | inr q =>
          exact congrArg (adjunctionLower (i := capAttach) (keptAttach negative hr hr0 hstrip))
            (injective_keptMap negative hr h)

end Poincare4D.CoreFramedTubeBridge.GeneratorCompression

