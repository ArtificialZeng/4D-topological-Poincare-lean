import PinnedPantsBoundaryRelation
import PantsBasedComposition
import ActualPantsBoundaryMaps

/-! The marked boundary relation in the ORIGINAL Seifert quotient surface.
Reference round-pants proofs are mapped by the actual 2/3 inclusion, then the
actual outside radial annuli and whole Hopf annulus transport all three circles.
The source space, original source circle and original basepoint are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PreferredFramingPantsBoundaryCell
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorSeifertSurface ActualCorrectedLongitudeAbelianNull FramingInvariant
open PreferredFramingSurfaceBoundaryWord ReferencePants

abbrev SourceGroup (s : Bool) := FundamentalGroup (surfaceSet s) (sourceBoundaryCircle s 0)
abbrev SourceAb (s : Bool) := Abelianization (SourceGroup s)

def sourceCircleClass (s : Bool) (f : C(Circle,surfaceSet s))
    (β : Path (sourceBoundaryCircle s 0) (f 1)) : SourceAb s :=
  Abelianization.of (markedMap f 1 β (FundamentalGroup.fromPath ⟦circleLoop⟧))

theorem sourceCircle_homotopy (s : Bool) (f g : C(Circle,surfaceSet s)) (H : f.Homotopy g)
    (β : Path (sourceBoundaryCircle s 0) (f 1)) (γ : Path (sourceBoundaryCircle s 0) (g 1)) :
    sourceCircleClass s f β = sourceCircleClass s g γ :=
  comm_marked_homotopy f g H 1 Abelianization.of β γ _

theorem sourceCircle_inverse (s : Bool) (f : C(Circle,surfaceSet s))
    (β : Path (sourceBoundaryCircle s 0) (f 1))
    (γ : Path (sourceBoundaryCircle s 0) ((f.comp circleInverse) 1)) :
    sourceCircleClass s (f.comp circleInverse) γ = (sourceCircleClass s f β)⁻¹ := by
  let h : circleInverse 1=1 := by simp [circleInverse]
  let γ₀ := β.cast rfl (congrArg f h)
  have he := congrArg Abelianization.of (markedMap_mapOfEq_comp circleInverse f 1 1 h β
    (FundamentalGroup.fromPath ⟦circleLoop⟧))
  rw [inverse_map_circleLoop,map_inv,map_inv] at he
  have hc := abelian_transport_independent γ γ₀
    (FundamentalGroup.map (f.comp circleInverse) 1 (FundamentalGroup.fromPath ⟦circleLoop⟧))
  exact hc.trans he.symm

/-- The original Hopf annulus, with its true c*z⁻¹ endpoint, followed by an
actual domain rotation. This retains the genuine free basepoint track. -/
def portsOppositeHomotopy (s : Bool) :
    (portCircleMap s false).Homotopy (clockwisePortCircle s true) := by
  let f := clockwisePortCircle s true
  let c := (hopfPhase s)⁻¹
  have he : f.comp (circleRotate c) = (portCircleMap s true).comp (reversedPhase s) := by
    apply ContinuousMap.ext
    intro z
    change portCircleMap s true ((c*z)⁻¹) = portCircleMap s true (hopfPhase s*z⁻¹)
    apply congrArg (portCircleMap s true)
    simp [c,mul_inv_rev,mul_comm]
  have H : (portCircleMap s false).Homotopy (f.comp (circleRotate c)) := by
    rw [he]
    exact portCircleHomotopy s
  exact H.trans (preRotateHomotopy f c).symm

def portUnitConnector (s b : Bool) : Path (sourceBoundaryCircle s 0) (portCircleMap s b 1) := by
  cases b
  · exact leftConnector s
  · exact (rightConnector s).trans
      ((PathConnectedSpace.somePath (hopfPhase s) (1:Circle)).map (portCircleMap s true).continuous)

def clockwiseConnector (s b : Bool) :
    Path (sourceBoundaryCircle s 0) (clockwisePortCircle s b 1) :=
  (portUnitConnector s b).cast rfl (by change portCircleMap s b ((1:Circle)⁻¹)=portCircleMap s b 1; simp)

/-- Cancellation uses the actual annulus, not a zero detector value. -/
theorem actual_ports_cancel (s : Bool) :
    sourceCircleClass s (clockwisePortCircle s true) (clockwiseConnector s true)*
      sourceCircleClass s (clockwisePortCircle s false) (clockwiseConnector s false) = 1 := by
  have hH := sourceCircle_homotopy s (portCircleMap s false) (clockwisePortCircle s true)
    (portsOppositeHomotopy s) (portUnitConnector s false) (clockwiseConnector s true)
  have hI := sourceCircle_inverse s (portCircleMap s false)
    (portUnitConnector s false) (clockwiseConnector s false)
  change sourceCircleClass s (clockwisePortCircle s false) (clockwiseConnector s false) = _ at hI
  rw [hI,hH,mul_inv_cancel]

theorem outerSourceCircle_base (s : Bool) : outerSourceCircle s 1=sourceBoundaryCircle s 0 := by
  simpa only [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero] using
    outerSourceCircle_original s 0

def originalOuterConnector (s : Bool) : Path (sourceBoundaryCircle s 0) (outerSourceCircle s 1) :=
  (Path.refl (outerSourceCircle s 1)).cast (outerSourceCircle_base s).symm rfl

def scaledOuterConnector (s : Bool) :
    Path (sourceBoundaryCircle s 0) (((scaledSurface s).comp (closedPantsCircle 0)) 1) :=
  ((outerRadialHomotopy s).evalAt 1).symm.cast (outerSourceCircle_base s).symm rfl

def pantsSourceConnector (s : Bool) : Path (sourceBoundaryCircle s 0) (scaledSurface s closedPantsBase.1) :=
  (scaledOuterConnector s).trans (outerConnector.symm.map (scaledSurface s).continuous)

def actualBoundaryConnector (s : Bool) (j : Fin 3) :
    Path (sourceBoundaryCircle s 0) (((scaledSurface s).comp (closedPantsCircle j)) 1) :=
  (pantsSourceConnector s).trans ((boundaryConnector j).map (scaledSurface s).continuous)

theorem actual_boundary_relation (s : Bool) :
    sourceCircleClass s ((scaledSurface s).comp (closedPantsCircle 0)) (actualBoundaryConnector s 0)*
      sourceCircleClass s ((scaledSurface s).comp (closedPantsCircle 2)) (actualBoundaryConnector s 2)*
      sourceCircleClass s ((scaledSurface s).comp (closedPantsCircle 1)) (actualBoundaryConnector s 1) = 1 := by
  let κ : FundamentalGroup ClosedPants closedPantsBase.1 →* SourceAb s :=
    Abelianization.of.comp (markedMap (scaledSurface s) closedPantsBase.1 (pantsSourceConnector s))
  have he := congrArg κ closedPants_boundary_relation
  simpa only [map_mul,map_one,κ,MonoidHom.comp_apply,markedMap_comp,sourceCircleClass,actualBoundaryConnector] using he

theorem outerSourceCircle_element (s : Bool) :
    FundamentalGroup.mapOfEq (outerSourceCircle s) (outerSourceCircle_base s)
      (FundamentalGroup.fromPath ⟦circleLoop⟧) = sourceBoundaryElement s := by
  rw [FundamentalGroup.mapOfEq_apply]
  apply CategoryTheory.End.ext
  change Path.Homotopic.Quotient.mk
    ((circleLoop.map (outerSourceCircle s).continuous).cast _ _) =
      Path.Homotopic.Quotient.mk (FramingInvariant.baseCircleLoop.map (sourceBoundaryCircle s).continuous)
  congr 1
  apply Path.ext
  funext t
  change outerSourceCircle s (Circle.exp (2*Real.pi*(t:ℝ))) =
    sourceBoundaryCircle s (FramingInvariant.baseCircleLoop t)
  have h := outerSourceCircle_original s (FramingInvariant.baseCircleLoop t)
  have ht : AddCircle.homeomorphCircle (show (1:ℝ)≠0 from one_ne_zero)
      (FramingInvariant.baseCircleLoop t) = Circle.exp (2*Real.pi*(t:ℝ)) := by
    rw [AddCircle.homeomorphCircle_apply,baseCircleLoop_apply]
    rw [AddCircle.toCircle_apply_mk,div_one]
  exact ht ▸ h

theorem original_outer_class (s : Bool) :
    sourceCircleClass s (outerSourceCircle s) (originalOuterConnector s) =
      Abelianization.of (sourceBoundaryElement s) := by
  unfold sourceCircleClass markedMap
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom]
  rw [show originalOuterConnector s =
    (Path.refl (outerSourceCircle s 1)).cast (outerSourceCircle_base s).symm rfl from rfl,
    transport_eq_cast]
  have ho := outerSourceCircle_element s
  rw [FundamentalGroup.mapOfEq_apply] at ho
  exact congrArg Abelianization.of ho

/-- Exact original source-boundary leaf, for BOTH signs and original basepoint. -/
theorem sourceBoundary_abelian_null (s : Bool) : SourceBoundaryAbelianNull s := by
  have h := actual_boundary_relation s
  have h₀ := (sourceCircle_homotopy s _ _ (outerRadialHomotopy s)
    (actualBoundaryConnector s 0) (originalOuterConnector s)).trans (original_outer_class s)
  have h₁ := sourceCircle_homotopy s _ _ (holeRadialHomotopy s false)
    (actualBoundaryConnector s 1) (clockwiseConnector s false)
  have h₂ := sourceCircle_homotopy s _ _ (holeRadialHomotopy s true)
    (actualBoundaryConnector s 2) (clockwiseConnector s true)
  change sourceCircleClass s ((scaledSurface s).comp (closedPantsCircle 1)) (actualBoundaryConnector s 1) =
    sourceCircleClass s (clockwisePortCircle s false) (clockwiseConnector s false) at h₁
  change sourceCircleClass s ((scaledSurface s).comp (closedPantsCircle 2)) (actualBoundaryConnector s 2) =
    sourceCircleClass s (clockwisePortCircle s true) (clockwiseConnector s true) at h₂
  rw [h₀,h₁,h₂,mul_assoc,actual_ports_cancel,mul_one] at h
  exact h

/-- The existing actual-exterior consumer is now supplied without a source
boundary or detector certificate premise. -/
theorem correctedLongitude_abelian_null (s : Bool) :
    Abelianization.of (PreferredFramingTraceObligation.correctedLongitudeElement s)=1 :=
  correctedLongitude_abelian_null_of_source_boundary s (sourceBoundary_abelian_null s)

end Poincare4D.PreferredFramingPantsBoundaryCell
