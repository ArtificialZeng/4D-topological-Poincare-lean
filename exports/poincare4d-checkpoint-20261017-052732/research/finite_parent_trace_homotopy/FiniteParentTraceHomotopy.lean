import Poincare4D.FiniteKinkParentReplacement
import Poincare4D.FinitePositiveGenerators
import Poincare4D.HomotopicParentAttachment

/-! The entire actual finite family of parent solid-torus attaching maps is
jointly homotopic to the specified positive circle maps in the literal
pinched interval. The normal disks are contracted before the proved free
circle homotopy is projected. No based equality or framing is asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.FiniteParentTraceHomotopy
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing FiniteKinkCoreGraph
open FiniteKinkParentReplacement
variable {n : ℕ}

/-- The two actual strong retractions give a strict left inverse on the
whole literal graph quotient, not merely an inverse up to homotopy. -/
theorem projection_inclusion (sign : Fin n → Bool) (q : PinchedInterval n) :
    projection sign (inclusion sign q) = q := by
  let y := intervalQuotientHomeomorph sign q
  have hcore : (FiniteKinkRetraction.strongDeformationRetractActualCore sign).retraction
      (y.val : FiniteKinkPlumbing.Space sign) = y.val := by
    apply Subtype.ext
    exact (FiniteKinkRetraction.strongDeformationRetractActualCore sign).retraction_eq y.val.2
  have hgraph : (strongDeformationRetractGraph sign).retraction y.val = y := by
    apply Subtype.ext
    exact (strongDeformationRetractGraph sign).retraction_eq y.2
  change (intervalQuotientHomeomorph sign).symm
    ((strongDeformationRetractGraph sign).retraction
      ((FiniteKinkRetraction.strongDeformationRetractActualCore sign).retraction
        (y.val : FiniteKinkPlumbing.Space sign))) = q
  rw [hcore, hgraph]
  exact (intervalQuotientHomeomorph sign).symm_apply_apply q

theorem inclusion_pinchedCircle (sign : Fin n → Bool) (k : Fin n) :
    (inclusion sign).comp (FiniteKinkFundamentalGroup.pinchedCircle n k) =
      FiniteKinkCoreCircles.circleMap sign k :=
  FiniteKinkFundamentalGroup.actual_circle_factorization sign k

theorem projection_canonicalCircle (sign : Fin n → Bool) (k : Fin n) :
    (projection sign).comp (FiniteKinkCoreCircles.circleMap sign k) =
      FiniteKinkFundamentalGroup.pinchedCircle n k := by
  rw [← inclusion_pinchedCircle sign k]
  ext z
  exact projection_inclusion sign _

/-- Actual normal-disk contraction, uniform over the full closed disk. -/
def normalContraction (p : I × closedBall (0 : Plane) normalRadius) :
    closedBall (0 : Plane) normalRadius :=
  ⟨AffineMap.lineMap (p.2 : Plane) (0 : Plane) (p.1 : ℝ),
    (convex_closedBall (0 : Plane) normalRadius).lineMap_mem p.2.2
      (by simp [normalRadius]) p.1.2⟩

theorem continuous_normalContraction : Continuous normalContraction := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

@[simp] theorem normalContraction_zero (w : closedBall (0 : Plane) normalRadius) :
    normalContraction (0,w) = w := by
  apply Subtype.ext
  exact AffineMap.lineMap_apply_zero _ _

@[simp] theorem normalContraction_one (w : closedBall (0 : Plane) normalRadius) :
    normalContraction (1,w) = GlobalPlumbingCore.normalZero := by
  apply Subtype.ext
  exact AffineMap.lineMap_apply_one _ _

def circleParameter (m : ℕ) : C(FiniteKinkPorts.OuterTorus m,loopCircle) :=
  (FiniteOuterCoordinates.circleCoordinate m : C(sphere (0 : Plane) (FiniteKinkPorts.outerRadius m),loopCircle)).comp
    ⟨Prod.fst,continuous_fst⟩

def tubeContraction (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) :
    (FiniteKinkActualChildren.attachMap sign count k).Homotopy
      ((FiniteKinkGeneratorTubes.coreCircle sign k).comp (circleParameter (count k))) where
  toFun p := FiniteKinkActualChildren.attachMap sign count k
    (p.2.1,normalContraction (p.1,p.2.2))
  continuous_toFun := (FiniteKinkActualChildren.attachMap sign count k).continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_normalContraction.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  map_zero_left a := by simp only [normalContraction_zero]
  map_one_left a := by
    rw [normalContraction_one,FiniteKinkActualChildren.attachMap_core]
    rfl

/-- One fixed continuous representative of the already proved positive free
circle homotopy is used on each discrete component, uniformly in its circle. -/
def centerHomotopy (sign : Fin n → Bool) (k : Fin n) :
    (FiniteKinkGeneratorTubes.coreCircle sign k).Homotopy
      (FiniteKinkCoreCircles.circleMap sign k) :=
  (FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle sign k).some

/-- The terminal map keeps the actual base angle and forgets only the
normal disk coordinate. Its circle is the increasing true-to-false one. -/
def canonicalMark (count : Fin n → ℕ) :
    C(FiniteKinkMarkedAttachment.Trace count,PinchedInterval n) :=
  ⟨fun a => FiniteKinkFundamentalGroup.pinchedCircle n a.1 (circleParameter (count a.1) a.2),
    continuous_sigma fun k => (FiniteKinkFundamentalGroup.pinchedCircle n k).continuous.comp
      (circleParameter (count k)).continuous⟩

theorem canonicalMark_apply (count : Fin n → ℕ) (a : FiniteKinkMarkedAttachment.Trace count) :
    canonicalMark count a = FiniteKinkFundamentalGroup.pinchedCircle n a.1
      (FiniteOuterCoordinates.circleCoordinate (count a.1) a.2.1) := rfl

def componentHomotopy (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) :
    ((projection sign).comp (FiniteKinkActualChildren.attachMap sign count k)).Homotopy
      ((FiniteKinkFundamentalGroup.pinchedCircle n k).comp (circleParameter (count k))) := by
  have h := (Homotopy.refl (projection sign)).comp
    ((tubeContraction sign count k).trans
      ((centerHomotopy sign k).compContinuousMap (circleParameter (count k))))
  have he : (projection sign).comp
      ((FiniteKinkCoreCircles.circleMap sign k).comp (circleParameter (count k))) =
        (FiniteKinkFundamentalGroup.pinchedCircle n k).comp (circleParameter (count k)) := by
    rw [← ContinuousMap.comp_assoc,projection_canonicalCircle]
  exact h.cast rfl he

/-- Joint continuity follows from the actual product/Sigma homeomorphism;
no compactness or common basepoint is silently used to paste components. -/
def traceHomotopy (sign : Fin n → Bool) (count : Fin n → ℕ) :
    (pinchedMark sign (FiniteKinkActualChildren.markedParent sign count)).Homotopy
      (canonicalMark count) where
  toFun p := componentHomotopy sign count p.2.1 (p.1,p.2.2)
  continuous_toFun := by
    let e : I × FiniteKinkMarkedAttachment.Trace count ≃ₜ
        Σ k : Fin n, FiniteKinkPorts.OuterTorus (count k) × I :=
      (Homeomorph.prodComm _ _).trans (Homeomorph.sigmaProdDistrib
        (X := fun k : Fin n => FiniteKinkPorts.OuterTorus (count k)) (Y := I))
    have hc : Continuous (fun a : Σ k : Fin n, FiniteKinkPorts.OuterTorus (count k) × I =>
        componentHomotopy sign count a.1 (a.2.2,a.2.1)) :=
      continuous_sigma fun k => (componentHomotopy sign count k).continuous.comp continuous_swap
    have he : (fun p : I × FiniteKinkMarkedAttachment.Trace count =>
        componentHomotopy sign count p.2.1 (p.1,p.2.2)) =
        (fun a : Σ k : Fin n, FiniteKinkPorts.OuterTorus (count k) × I =>
          componentHomotopy sign count a.1 (a.2.2,a.2.1)) ∘ e := by
      funext p
      rcases p with ⟨u,⟨k,a⟩⟩
      rfl
    rw [he]
    exact hc.comp e.continuous
  map_zero_left a := (componentHomotopy sign count a.1).apply_zero a.2
  map_one_left a := (componentHomotopy sign count a.1).apply_one a.2

theorem traceHomotopy_component (sign : Fin n → Bool) (count : Fin n → ℕ)
    (k : Fin n) (u : I) (a : FiniteKinkPorts.OuterTorus (count k)) :
    traceHomotopy sign count (u,⟨k,a⟩) = componentHomotopy sign count k (u,a) := rfl

/-- On the full terminal normal disk, every real circle parameter is read
back as precisely the actual positive pinched-interval representative. -/
theorem canonicalMark_interval (count : Fin n → ℕ) (k : Fin n) (t : I)
    (w : closedBall (0 : Plane) normalRadius) :
    canonicalMark count ⟨k,((FiniteOuterCoordinates.circleCoordinate (count k)).symm
      ((t : ℝ) : loopCircle),w)⟩ =
        FiniteKinkFundamentalGroup.quotientMap n
          (FiniteKinkFundamentalGroup.parameterPoint n k t) := by
  rw [canonicalMark_apply,Homeomorph.apply_symm_apply,
    FiniteKinkFundamentalGroup.pinchedCircle_interval]

/-- The full actual pinched-parent model is normalized using the genuine
joint parent-leg homotopy. Every original child and parent point is retained
by this comparison; cylinder interiors are allowed to move. -/
def normalizedEquiv (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    FiniteKinkParentReplacement.PinchedModel sign count childSign ≃ₕ
      DoubleCylinderHomotopyEquiv.Span (FiniteChildrenCollarAbsorption.outerMap childSign)
        (canonicalMark count) :=
  HomotopicParentAttachment.spanEquiv (FiniteChildrenCollarAbsorption.outerMap childSign)
    (traceHomotopy sign count)

end Poincare4D.FiniteParentTraceHomotopy
