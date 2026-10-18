import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionOutside

/-! The complete four original boundary arcs of the CENTRAL actual disk,
with the exact same parameters as the actual planar cut contour. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCentralBoundaryCurve
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorCentralCompression GeneratorCentralEmbedding GeneratorAnnulusCut
open GeneratorOutsideCutQuad GeneratorOutsideCutSource GeneratorCompressionOutside GeneratorMarkedQuadrilateral
abbrev E2 := Schoenflies.Plane
abbrev Side := Bool×Bool
variable {r : ℝ}

def squareModel (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Central negative hr0 hr≃ₜSchoenflies.Plane.closedSquare (0:E2) 1 :=
  (centralSquare negative hr0 hr hstrip).trans GeneratorCapSquare.squareCoordinates.symm

def centralPlane (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) : C(Central negative hr0 hr,E2) :=
  ⟨fun p=>(squareModel negative hr0 hr hstrip p).val,
    continuous_subtype_val.comp (squareModel negative hr0 hr hstrip).continuous⟩

theorem isClosedEmbedding_centralPlane (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (centralPlane negative hr0 hr hstrip) :=
  (Schoenflies.Plane.isClosed_closedSquare 0 1).isClosedEmbedding_subtypeVal.comp
    (squareModel negative hr0 hr hstrip).isClosedEmbedding

theorem range_centralPlane (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    range (centralPlane negative hr0 hr hstrip)=Schoenflies.Plane.closedSquare (0:E2) 1 := by
  change range (Subtype.val∘squareModel negative hr0 hr hstrip)=_
  rw [range_comp,(squareModel negative hr0 hr hstrip).surjective.range_eq,image_univ,Subtype.range_coe]

def boundaryPoint (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (i : Side) (t : unitInterval) : Central negative hr0 hr :=
  if i.1 then
    if i.2 then adjunctionCell (localAttach negative hr0 hr) GeneratorCentralCompression.capAttach
      (localPortLong negative hr0 hr hstrip false t)
    else adjunctionLower (i:=localAttach negative hr0 hr) GeneratorCentralCompression.capAttach
      (true,lowerCap (unitInterval.symm t))
  else
    if i.2 then adjunctionCell (localAttach negative hr0 hr) GeneratorCentralCompression.capAttach
      (localPortLong negative hr0 hr hstrip true (unitInterval.symm t))
    else adjunctionLower (i:=localAttach negative hr0 hr) GeneratorCentralCompression.capAttach (false,lowerCap t)

theorem continuous_boundaryPoint (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (i : Side) :
    Continuous (boundaryPoint negative hr0 hr hstrip i) := by
  have hl : Continuous lowerCap := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
  rcases i with ⟨b,c⟩
  cases b <;> cases c
  · exact (continuous_adjunctionLower _ _).comp (continuous_const.prodMk hl)
  · exact (continuous_adjunctionCell _ _).comp
      ((localPortLong negative hr0 hr hstrip true).continuous.comp unitInterval.continuous_symm)
  · exact (continuous_adjunctionLower _ _).comp (continuous_const.prodMk (hl.comp unitInterval.continuous_symm))
  · exact (continuous_adjunctionCell _ _).comp (localPortLong negative hr0 hr hstrip false).continuous

def outsideBoundary (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (i : Side) (t : unitInterval) : outsideKeptSet negative hr :=
  if i.1 then
    if i.2 then outsidePort negative hr0 hr hstrip false t
    else outsideEdge negative hr0 hr hstrip true (unitInterval.symm t)
  else
    if i.2 then outsidePort negative hr0 hr hstrip true t
    else outsideEdge negative hr0 hr hstrip false t

theorem boundaryPoint_read (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (i : Side) (t : unitInterval) :
    centralInclusion negative hr0 hr hstrip (boundaryPoint negative hr0 hr hstrip i t)=
      outsideMap negative hr0 hr hstrip (outsideBoundary negative hr0 hr hstrip i t) := by
  rcases i with ⟨b,c⟩
  cases b <;> cases c
  · exact cap_lower_outsideMap negative hr0 hr hstrip false t
  · have he := localPort_outsideInclusion negative hr0 hr hstrip true (unitInterval.symm t)
    simp only [↓reduceIte,unitInterval.symm_symm] at he
    exact congrArg (adjunctionLower (i:=GeneratorCompression.capAttach)
      (GeneratorCompression.keptAttach negative hr hr0 hstrip)) he
  · exact cap_lower_outsideMap negative hr0 hr hstrip true (unitInterval.symm t)
  · have he := localPort_outsideInclusion negative hr0 hr hstrip false t
    simp only [Bool.false_eq_true,↓reduceIte] at he
    exact congrArg (adjunctionLower (i:=GeneratorCompression.capAttach)
      (GeneratorCompression.keptAttach negative hr hr0 hstrip)) he

def boundaryCurve (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (i : Side) : C(unitInterval,E2) :=
  (centralPlane negative hr0 hr hstrip).comp
    ⟨boundaryPoint negative hr0 hr hstrip i,continuous_boundaryPoint negative hr0 hr hstrip i⟩

def quadSide (Q : Quad) (i : Side) : C(unitInterval,E2) :=
  if i.1 then if i.2 then Q.k else Q.h else if i.2 then Q.g else Q.f

theorem outsideBoundary_value (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (i : Side) (t : unitInterval) :
    GeneratorOutsideCutQuad.repr ((outsideBoundary negative hr0 hr hstrip i t).val:Plane)=
      quadSide (outsideQuad hr0 hrpi hstrip) i t := by
  rcases i with ⟨b,c⟩
  cases b <;> cases c <;> rfl

/-- Actual equality in the original compression controls ALL parameters
of the four boundary arcs, and detects no additional cross fibers. -/
theorem boundaryCurve_eq_iff (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (i k : Side) (t u : unitInterval) :
    boundaryCurve negative hr0 hr hstrip i t=boundaryCurve negative hr0 hr hstrip k u↔
      quadSide (outsideQuad hr0 hrpi hstrip) i t=quadSide (outsideQuad hr0 hrpi hstrip) k u := by
  rw [←outsideBoundary_value negative hr0 hrpi hr hstrip i t,←outsideBoundary_value negative hr0 hrpi hr hstrip k u,
    GeneratorOutsideCutQuad.repr.injective.eq_iff]
  constructor
  · intro he
    have hp := (isClosedEmbedding_centralPlane negative hr0 hr hstrip).injective he
    have hc := congrArg (centralInclusion negative hr0 hr hstrip) hp
    change centralInclusion negative hr0 hr hstrip (boundaryPoint negative hr0 hr hstrip i t)=
      centralInclusion negative hr0 hr hstrip (boundaryPoint negative hr0 hr hstrip k u) at hc
    rw [boundaryPoint_read,boundaryPoint_read] at hc
    exact congrArg (fun p : outsideKeptSet negative hr=>(p.val:Plane))
      (injective_outsideMap negative hr0 hr hstrip hc)
  · intro he
    have hp : outsideBoundary negative hr0 hr hstrip i t=outsideBoundary negative hr0 hr hstrip k u :=
      Subtype.ext (Subtype.ext he)
    apply congrArg (centralPlane negative hr0 hr hstrip)
    apply injective_centralInclusion negative hr0 hr hstrip
    change centralInclusion negative hr0 hr hstrip (boundaryPoint negative hr0 hr hstrip i t)=
      centralInclusion negative hr0 hr hstrip (boundaryPoint negative hr0 hr hstrip k u)
    rw [boundaryPoint_read,boundaryPoint_read,hp]

def centralQuad (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) : Quad where
  f := boundaryCurve negative hr0 hr hstrip (false,false)
  g := boundaryCurve negative hr0 hr hstrip (false,true)
  h := boundaryCurve negative hr0 hr hstrip (true,false)
  k := boundaryCurve negative hr0 hr hstrip (true,true)
  fi := by
    intro t u he
    exact (outsideQuad hr0 hrpi hstrip).fi ((boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (false,false) (false,false) t u).mp he)
  gi := by
    intro t u he
    exact (outsideQuad hr0 hrpi hstrip).gi ((boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (false,true) (false,true) t u).mp he)
  hi := by
    intro t u he
    exact (outsideQuad hr0 hrpi hstrip).hi ((boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (true,false) (true,false) t u).mp he)
  ki := by
    intro t u he
    exact (outsideQuad hr0 hrpi hstrip).ki ((boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (true,true) (true,true) t u).mp he)
  fg := fun t u=>(boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (false,false) (false,true) t u).trans ((outsideQuad hr0 hrpi hstrip).fg t u)
  gh := fun t u=>(boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (false,true) (true,false) t u).trans ((outsideQuad hr0 hrpi hstrip).gh t u)
  hk := fun t u=>(boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (true,false) (true,true) t u).trans ((outsideQuad hr0 hrpi hstrip).hk t u)
  kf := fun t u=>(boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (true,true) (false,false) t u).trans ((outsideQuad hr0 hrpi hstrip).kf t u)
  fh := fun t u he=>(outsideQuad hr0 hrpi hstrip).fh t u
    ((boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (false,false) (true,false) t u).mp he)
  gk := fun t u he=>(outsideQuad hr0 hrpi hstrip).gk t u
    ((boundaryCurve_eq_iff negative hr0 hrpi hr hstrip (false,true) (true,true) t u).mp he)

/-- One actual ambient planar homeomorphism now matches the FOUR original
central-compression arcs to the FOUR actual outside cut-contour arcs. -/
theorem exists_boundary_matching (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    ∃F : E2≃ₜE2,∀i : Side,∀t : unitInterval,
      F (boundaryCurve negative hr0 hr hstrip i t)=quadSide (outsideQuad hr0 hrpi hstrip) i t := by
  obtain ⟨F,hf,hg,hh,hk⟩ := (centralQuad negative hr0 hrpi hr hstrip).exists_ambient (outsideQuad hr0 hrpi hstrip)
  refine ⟨F,?_⟩
  rintro ⟨b,c⟩ t
  cases b <;> cases c
  · exact hf t
  · exact hg t
  · exact hh t
  · exact hk t
end Poincare4D.CoreFramedTubeBridge.GeneratorCentralBoundaryCurve
