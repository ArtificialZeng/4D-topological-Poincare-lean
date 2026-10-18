import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalPortOutside

/-! Complete original outside representative maps into the original capped
compression, with exact cap-return and whole-port seam formulas. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCompressionOutside
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorOutsideCutQuad GeneratorOutsideFilledBand GeneratorOutsideCutSource
open GeneratorLocalPortOutside GeneratorAnnulusCut GeneratorSeifertSurface
variable {r : ℝ}

def outsideKeptInclusion (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    C(outsideKeptSet negative hr,GeneratorCompression.KeptSurface negative hr) :=
  ⟨fun p=>⟨GeneratorOutsideSurface.outsideSurface negative p.val,
    Or.inl (by rfl),p.property⟩,
    ((GeneratorOutsideSurface.outsideSurface negative).continuous.comp continuous_subtype_val).subtype_mk _⟩

def outsideMap (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(outsideKeptSet negative hr,GeneratorCompression.Compression negative hr hr0 hstrip) :=
  ⟨fun p=>adjunctionLower (i:=GeneratorCompression.capAttach)
      (GeneratorCompression.keptAttach negative hr hr0 hstrip) (outsideKeptInclusion negative hr p),
    (continuous_adjunctionLower _ _).comp (outsideKeptInclusion negative hr).continuous⟩

theorem injective_outsideMap (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) : Function.Injective (outsideMap negative hr0 hr hstrip) := by
  have hi : Function.Injective GeneratorCompression.capAttach := by
    intro a b he
    apply Prod.ext
    · exact congrArg (fun p : GeneratorCompression.CapSource=>p.1) he
    · apply (AddCircle.homeomorphCircle one_ne_zero).injective
      apply Subtype.ext
      exact congrArg (fun p : GeneratorCompression.CapSource=>(p.2:Plane)) he
  intro p q he
  have hh := Manifold.Attachment.adjunctionLower_injective GeneratorCompression.capAttach
    (GeneratorCompression.keptAttach negative hr hr0 hstrip) hi he
  exact Subtype.ext ((GeneratorOutsideSurface.isClosedEmbedding_outsideSurface negative).injective
    (congrArg Subtype.val hh))

def baseOfStrip (hstrip : r≤GeneratorOutsideRibbon.radius) (q : SmallStrip r) : outsideBase :=
  GeneratorOutsideSurface.ribbonBase (q.1,Set.inclusion (closedBall_subset_closedBall hstrip) q.2)

def outsideEdge (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) : C(unitInterval,outsideKeptSet negative hr) :=
  ⟨fun t=>⟨baseOfStrip hstrip (t,GeneratorOutsideCutQuad.endNormal hr0 b),by
    apply (mem_outsideKept_iff negative hr hstrip _).mpr
    rintro ⟨q,hq,he⟩
    have hpoint : strip hstrip q=strip hstrip (t,GeneratorOutsideCutQuad.endNormal hr0 b) := he
    have hu := congrArg (fun p : SmallStrip r=>(p.2:ℝ)) (injective_strip hstrip hpoint)
    rw [hu] at hq
    cases b <;> simp [GeneratorOutsideCutQuad.endNormal,abs_of_pos hr0] at hq⟩,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (strip hstrip).continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem outsideEdge_keptAttach (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) (t : unitInterval) :
    outsideKeptInclusion negative hr (outsideEdge negative hr0 hr hstrip b t)=
      GeneratorCompression.keptAttach negative hr hr0 hstrip (b,((1-(t:ℝ)/2:ℝ):loopCircle)) := by
  apply Subtype.ext
  change GeneratorOutsideSurface.outsideSurface negative (GeneratorOutsideSurface.ribbonBase
    (t,Set.inclusion (closedBall_subset_closedBall hstrip) (GeneratorOutsideCutQuad.endNormal hr0 b)))=_
  rw [GeneratorOutsideSurface.outsideSurface_ribbon,←BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time]
  rfl

def lowerCap (t : unitInterval) : GeneratorRadiusChange.HandleDisk :=
  ⟨(Circle.exp (-Real.pi*(t:ℝ)):Plane),mem_closedBall_zero_iff.mpr (le_of_eq (Circle.norm_coe _))⟩

theorem capAttach_outside (b : Bool) (t : unitInterval) :
    GeneratorCompression.capAttach (b,((1-(t:ℝ)/2:ℝ):loopCircle))=(b,lowerCap t) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (AddCircle.homeomorphCircle one_ne_zero ((1-(t:ℝ)/2:ℝ):loopCircle):Plane)=Circle.exp (-Real.pi*(t:ℝ))
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    rw [show 2*Real.pi/1*(1-(t:ℝ)/2)= -Real.pi*(t:ℝ)+2*Real.pi by ring,Circle.exp_add_two_pi]

theorem cap_lower_outsideMap (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) (t : unitInterval) :
    GeneratorCentralEmbedding.capsMap negative hr0 hr hstrip (b,lowerCap t)=
      outsideMap negative hr0 hr hstrip (outsideEdge negative hr0 hr hstrip b t) := by
  rw [←capAttach_outside]
  change adjunctionCell GeneratorCompression.capAttach (GeneratorCompression.keptAttach negative hr hr0 hstrip)
    (GeneratorCompression.capAttach (b,((1-(t:ℝ)/2:ℝ):loopCircle)))=_
  rw [adjunction_coherence,←outsideEdge_keptAttach]
  rfl

def outsidePort (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) : C(unitInterval,outsideKeptSet negative hr) :=
  ⟨fun t=>⟨outsideLongBase b r t,by
    let s : unitInterval := if b then unitInterval.symm t else t
    have he := localPortLong_outsideSurface negative hr0 hr hstrip b s
    have hst : (if b then unitInterval.symm s else s)=t := by cases b <;> simp [s]
    rw [hst] at he
    change GeneratorOutsideSurface.outsideSurface negative (outsideLongBase b r t)∉range (GeneratorCompression.openTube negative hr)
    rw [←he]
    exact (localPortLong negative hr0 hr hstrip b s).property⟩,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (GeneratorOutsideCutQuad.longArc b).continuous⟩

theorem localPort_outsideInclusion (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) (t : unitInterval) :
    localKeptInclusion negative hr (localPortLong negative hr0 hr hstrip b t)=
      outsideKeptInclusion negative hr (outsidePort negative hr0 hr hstrip b (if b then unitInterval.symm t else t)) := by
  apply Subtype.ext
  exact localPortLong_outsideSurface negative hr0 hr hstrip b t
end Poincare4D.CoreFramedTubeBridge.GeneratorCompressionOutside
