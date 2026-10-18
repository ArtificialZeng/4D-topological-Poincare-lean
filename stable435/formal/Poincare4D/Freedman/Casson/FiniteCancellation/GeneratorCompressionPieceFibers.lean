import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCentralFilledDisk

/-! Whole cross-fibres between the original compression pieces. Every
central/outside coincidence is one of the four fully marked boundary arcs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionPieceFibers
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorAnnulusCut GeneratorCompressionDisk GeneratorCentralCompression GeneratorCentralEmbedding
open GeneratorOutsideCutSource GeneratorCompressionOutside GeneratorLocalCutBoundary
open GeneratorCentralBoundaryCurve
variable {r : ℝ}

private theorem injective_originalCapAttach : Function.Injective GeneratorCompression.capAttach := by
  intro a b he
  apply Prod.ext
  · exact congrArg (fun p : GeneratorCompression.CapSource=>p.1) he
  · apply (AddCircle.homeomorphCircle one_ne_zero).injective
    apply Subtype.ext
    exact congrArg (fun p : GeneratorCompression.CapSource=>(p.2:Plane)) he

theorem local_eq_outside (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : LocalKept negative hr) (q : outsideKeptSet negative hr)
    (he : localMap negative hr0 hr hstrip p=outsideMap negative hr0 hr hstrip q) :
    ∃b : Bool,∃t : unitInterval,p=localPortLong negative hr0 hr hstrip b t ∧
      q=outsidePort negative hr0 hr hstrip b (if b then unitInterval.symm t else t) := by
  have hk := Manifold.Attachment.adjunctionLower_injective GeneratorCompression.capAttach
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) injective_originalCapAttach he
  have hb : (annulusInclusion negative p.val:Space negative)=
      (GeneratorOutsideSurface.outsideSurface negative q.val:Space negative) :=
    congrArg (fun x : GeneratorCompression.KeptSurface negative hr=>(x.val:Space negative)) hk
  have hout : (annulusInclusion negative p.val:Space negative)∈range (outsideInclusion negative) :=
    ⟨_,hb.symm⟩
  have hs : ∃b : Bool,p.val.1=portSigma b := by
    rcases annulus_in_outside_end negative p.val hout with h|h
    · exact ⟨false,Subtype.ext h⟩
    · exact ⟨true,Subtype.ext h⟩
  obtain ⟨b,hs⟩ := hs
  obtain ⟨t,hp⟩ := port_mem_range_localPortLong negative hr0 hr hstrip b p hs
  refine ⟨b,t,hp.symm,?_⟩
  apply (injective_outsideMap negative hr0 hr hstrip)
  rw [←he,←hp]
  exact congrArg (adjunctionLower (i:=GeneratorCompression.capAttach)
    (GeneratorCompression.keptAttach negative hr hr0 hstrip))
    (localPort_outsideInclusion negative hr0 hr hstrip b t)

theorem cap_eq_outside (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Caps) (q : outsideKeptSet negative hr)
    (he : capsMap negative hr0 hr hstrip p=outsideMap negative hr0 hr hstrip q) :
    ∃b : Bool,∃t : unitInterval,p=(b,lowerCap t) ∧ q=outsideEdge negative hr0 hr hstrip b t := by
  have hh := congrArg (GeneratorCompression.compressionMap negative hr hr0 hstrip) he
  obtain ⟨a,ha,hq⟩ := (GeneratorCompression.cap_eq_kept_iff negative hr hr0 hstrip p
    (outsideKeptInclusion negative hr q)).mp hh
  let u := GeneratorOutsideCutQuad.endNormal hr0 a.1
  have hc : BoundaryPeriodicFamily.periodicFamily negative (a.2,transverse negative hr u)=
      GeneratorOutsideSurface.outsideSurface negative q.val := by
    exact congrArg (fun x : GeneratorCompression.KeptSurface negative hr=>x.val) hq
  obtain ⟨t,ht⟩ := periodic_outside_witness negative hr a.2 u
    (by rw [hc]; exact ⟨_,rfl⟩)
  have hθ : a.2=((1-(t:ℝ)/2:ℝ):loopCircle) := by
    let w := GeneratorCompression.endNormal hr0 a.1
    let w' : closedBall (0:Plane) (ExplicitProtectedTube.radius negative) :=
      Set.inclusion (closedBall_subset_closedBall hr.le) w
    have htube : ExplicitProtectedTube.tube negative (((1-(t:ℝ)/2:ℝ):loopCircle),w')=
        ExplicitProtectedTube.tube negative (a.2,w') := by
      change BoundaryPeriodicFamily.periodicFamily negative (((1-(t:ℝ)/2:ℝ):loopCircle),transverse negative hr u)=
        BoundaryPeriodicFamily.periodicFamily negative (a.2,transverse negative hr u)
      rw [BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time]
      exact ht
    exact (congrArg Prod.fst ((ExplicitProtectedTube.isClosedEmbedding_tube negative).injective htube)).symm
  have hp : p=(a.1,lowerCap t) := by
    rw [show a=(a.1,((1-(t:ℝ)/2:ℝ):loopCircle)) from Prod.ext rfl hθ,
      capAttach_outside] at ha
    exact ha.symm
  refine ⟨a.1,t,hp,?_⟩
  apply (injective_outsideMap negative hr0 hr hstrip)
  rw [←he,hp,cap_lower_outsideMap]

/-- The ENTIRE intersection of the central closed disk and the kept
outside is exactly its four original marked arcs, not only their germs. -/
theorem central_eq_outside_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Central negative hr0 hr) (q : outsideKeptSet negative hr) :
    centralInclusion negative hr0 hr hstrip p=outsideMap negative hr0 hr hstrip q ↔
      ∃i : Side,∃t : unitInterval,p=boundaryPoint negative hr0 hr hstrip i t ∧
      q=GeneratorCentralBoundaryCurve.outsideBoundary negative hr0 hr hstrip i t := by
  constructor
  · intro he
    induction p using Quot.ind with
    | mk p =>
      cases p with
      | inl p =>
        obtain ⟨b,t,rfl,rfl⟩ := local_eq_outside negative hr0 hr hstrip p q he
        cases b
        · exact ⟨(true,true),t,rfl,rfl⟩
        · refine ⟨(false,true),unitInterval.symm t,?_,?_⟩
          · simp only [boundaryPoint,Bool.false_eq_true,↓reduceIte,unitInterval.symm_symm]
            rfl
          · simp only [GeneratorCentralBoundaryCurve.outsideBoundary,Bool.false_eq_true,↓reduceIte]
      | inr p =>
        obtain ⟨b,t,rfl,rfl⟩ := cap_eq_outside negative hr0 hr hstrip p q he
        cases b
        · exact ⟨(false,false),t,rfl,rfl⟩
        · refine ⟨(true,false),unitInterval.symm t,?_,?_⟩
          · simp only [boundaryPoint,Bool.false_eq_true,↓reduceIte,unitInterval.symm_symm]
            rfl
          · simp only [GeneratorCentralBoundaryCurve.outsideBoundary,Bool.false_eq_true,↓reduceIte,unitInterval.symm_symm]
  · rintro ⟨i,t,rfl,rfl⟩
    exact boundaryPoint_read negative hr0 hr hstrip i t

end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionPieceFibers
