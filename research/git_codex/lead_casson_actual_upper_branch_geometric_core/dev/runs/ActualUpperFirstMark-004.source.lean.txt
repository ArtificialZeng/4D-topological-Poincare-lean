import ActualUpperNativeGraph
import Poincare4D.FiniteAttachmentNormalization

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3 (blockIn)
open ActualCorrectedFrontier (reparamAttach attaching)
open FiniteKinkParentReplacement (inclusion)
open CoreFramedTubeBridge (explicitAttachMap)

variable (T : LevelTree) (v : Vertex T 6)

abbrev FirstCount (w : BranchVertex T v 1) := T.kinkCount 7 w.val
abbrev FirstTrace := FiniteKinkMarkedAttachment.Trace (FirstCount T v)

def firstPort (w : BranchVertex T v 1) : Fin (T.kinkCount 6 v) :=
  Fin.cast (congrArg (T.kinkCount 6) w.property) (T.children 6 w.val).2

/-- The actual inverse-twisted parent leg in root block coordinates. -/
def firstParentMark : C(FirstTrace T v,FiniteKinkPlumbing.Space (T.sign 6 v)) :=
  ((branchRootHomeomorph T v).symm :
    C(Branch T v 0,FiniteKinkPlumbing.Space (T.sign 6 v))).comp
      (AdjunctionGroupGeneration.parentMap (branchReparamAttach T v 0))

theorem firstParentMark_apply (w : BranchVertex T v 1)
    (a : FiniteKinkPorts.OuterTorus (FirstCount T v w)) :
    firstParentMark T v ⟨w,a⟩ =
      explicitAttachMap (T.sign 6 v) (fun _ => FirstCount T v w) (firstPort T v w)
        ((FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)).symm a) := by
  let p := (FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)).symm a
  apply (branchRootHomeomorph T v).injective
  change (branchRootHomeomorph T v) ((branchRootHomeomorph T v).symm
    (branchReparamAttach T v 0 w a)) = _
  rw [Homeomorph.apply_symm_apply, branchRootHomeomorph_apply]
  apply Subtype.ext
  change attaching T 6 w.val p =
    blockIn T 6 6 le_rfl v (explicitAttachMap (T.sign 6 v) (fun _ => FirstCount T v w)
      (firstPort T v w) p)
  have h (a' : PortIndex T 6) (ha : a'.1 = v) :
      blockIn T 6 6 le_rfl a'.1
        (explicitAttachMap (T.sign 6 a'.1) (fun _ => FirstCount T v w) a'.2 p) =
      blockIn T 6 6 le_rfl v
        (explicitAttachMap (T.sign 6 v) (fun _ => FirstCount T v w)
          (Fin.cast (congrArg (T.kinkCount 6) ha) a'.2) p) := by
    rcases a' with ⟨u,k⟩
    change u = v at ha
    subst u
    rfl
  exact h (T.children 6 w.val) w.property

private theorem firstPort_spec (w : BranchVertex T v 1) :
    T.children 6 w.val = ⟨v, firstPort T v w⟩ := by
  have h : ∀ (a : PortIndex T 6) (ha : a.1 = v),
      a = ⟨v, Fin.cast (congrArg (T.kinkCount 6) ha) a.2⟩ := by
    rintro ⟨j,k⟩ hj
    change j = v at hj
    subst j
    rfl
  exact h (T.children 6 w.val) w.property

theorem firstPort_injective : Function.Injective (firstPort T v) := by
  intro w u h
  exact Subtype.ext ((T.children 6).injective ((firstPort_spec T v w).trans
    ((congrArg (Sigma.mk v) h).trans (firstPort_spec T v u).symm)))

theorem firstPort_surjective : Function.Surjective (firstPort T v) := by
  intro i
  let a : PortIndex T 6 := ⟨v,i⟩
  let w : BranchVertex T v 1 := branchChild T v (k := 0) ⟨v,rfl⟩ i
  have h : T.children 6 w.val = a := (T.children 6).apply_symm_apply a
  have he : (⟨v,firstPort T v w⟩ : PortIndex T 6) = ⟨v,i⟩ :=
    (firstPort_spec T v w).symm.trans h
  exact ⟨w,eq_of_heq (Sigma.mk.inj he).2⟩

private theorem explicitAttach_center {n q : ℕ} (s : Fin n → Bool) (i : Fin n)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius q)) :
    explicitAttachMap s (fun _ => q) i (z,GlobalPlumbingCore.normalZero) =
      FiniteKinkGeneratorTubes.coreCircle s i (FiniteOuterCoordinates.circleCoordinate q z) := by
  rw [← ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
  change ExplicitFiniteGeneratorTubes.tube s i
    (FiniteOuterCoordinates.torusCoordinates q (ExplicitFiniteGeneratorTubes.radius s i)
      (ExplicitFiniteGeneratorTubes.radius_pos s i) (z,GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core]
  rfl

private def explicitTubeHomotopy {n q : ℕ} (s : Fin n → Bool) (i : Fin n) :
    (explicitAttachMap s (fun _ => q) i).Homotopy
      ((FiniteKinkGeneratorTubes.coreCircle s i).comp (FiniteParentTraceHomotopy.circleParameter q)) where
  toFun p := explicitAttachMap s (fun _ => q) i
    (p.2.1,FiniteParentTraceHomotopy.normalContraction (p.1,p.2.2))
  continuous_toFun := (explicitAttachMap s (fun _ => q) i).continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (FiniteParentTraceHomotopy.continuous_normalContraction.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  map_zero_left a := by simp only [FiniteParentTraceHomotopy.normalContraction_zero]
  map_one_left a := by rw [FiniteParentTraceHomotopy.normalContraction_one, explicitAttach_center]; rfl

def firstGraphMark :
    C(FirstTrace T v,FiniteKinkCoreGraph.PinchedInterval (T.kinkCount 6 v)) :=
  ⟨fun a => FiniteKinkFundamentalGroup.pinchedCircle _ (firstPort T v a.1)
    (FiniteOuterCoordinates.circleCoordinate (FirstCount T v a.1) a.2.1),
    continuous_sigma fun w => (FiniteKinkFundamentalGroup.pinchedCircle _ (firstPort T v w)).continuous.comp
      ((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).continuous.comp continuous_fst)⟩

theorem firstGraphMark_interval (w : BranchVertex T v 1) (t : I)
    (b : closedBall (0 : Plane) normalRadius) :
    firstGraphMark T v ⟨w,((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).symm
      ((t : ℝ) : loopCircle),b)⟩ =
      FiniteKinkFundamentalGroup.quotientMap (T.kinkCount 6 v)
        (FiniteKinkFundamentalGroup.parameterPoint (T.kinkCount 6 v) (firstPort T v w) t) := by
  change FiniteKinkFundamentalGroup.pinchedCircle _ (firstPort T v w)
    (FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)
      ((FiniteOuterCoordinates.circleCoordinate (FirstCount T v w)).symm ((t : ℝ) : loopCircle))) = _
  rw [Homeomorph.apply_symm_apply, FiniteKinkFundamentalGroup.pinchedCircle_interval]

private def firstComponentMotion (w : BranchVertex T v 1) :
    ((firstParentMark T v).comp (ContinuousMap.sigmaMk (X := fun u : BranchVertex T v 1 => FiniteKinkPorts.OuterTorus (FirstCount T v u)) w)).Homotopy
      (((inclusion (T.sign 6 v)).comp (firstGraphMark T v)).comp (ContinuousMap.sigmaMk (X := fun u : BranchVertex T v 1 => FiniteKinkPorts.OuterTorus (FirstCount T v u)) w)) := by
  let n := FirstCount T v w
  let s := T.sign 6 v
  let i := firstPort T v w
  let e := FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)
  have he (a : FiniteKinkPorts.OuterTorus n) : (e.symm a).1 = a.1 :=
    (FiniteCorrectedOuterMark.markingTwist_base _ (e.symm a)).symm.trans
      (congrArg Prod.fst (e.apply_symm_apply a))
  let H := (explicitTubeHomotopy (q := n) s i).trans
    ((FiniteParentTraceHomotopy.centerHomotopy s i).compContinuousMap
      (FiniteParentTraceHomotopy.circleParameter n))
  refine (H.compContinuousMap (e.symm : C(_, _))).cast ?_ ?_
  · exact ContinuousMap.ext fun a => (firstParentMark_apply T v w a).symm
  · apply ContinuousMap.ext
    intro a
    change FiniteKinkCoreCircles.circleMap s i
      (FiniteOuterCoordinates.circleCoordinate n (e.symm a).1) =
      inclusion s (FiniteKinkFundamentalGroup.pinchedCircle _ i
        (FiniteOuterCoordinates.circleCoordinate n a.1))
    rw [he]
    exact (DFunLike.congr_fun (FiniteParentTraceHomotopy.inclusion_pinchedCircle s i) _).symm

/-- A joint full-torus normalization of the actual corrected parent leg. -/
def firstParentMotion : (firstParentMark T v).Homotopy
    ((inclusion (T.sign 6 v)).comp (firstGraphMark T v)) where
  toFun p := firstComponentMotion T v p.2.1 (p.1,p.2.2)
  continuous_toFun := by
    let e : I × FirstTrace T v ≃ₜ Σ w : BranchVertex T v 1,
        FiniteKinkPorts.OuterTorus (FirstCount T v w) × I :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    let f : (Σ w : BranchVertex T v 1, FiniteKinkPorts.OuterTorus (FirstCount T v w) × I) →
        FiniteKinkPlumbing.Space (T.sign 6 v) :=
      fun a => firstComponentMotion T v a.1 (a.2.2,a.2.1)
    have hf : Continuous f :=
      continuous_sigma fun w => (firstComponentMotion T v w).continuous.comp continuous_swap
    change Continuous (f ∘ e)
    exact hf.comp e.continuous
  map_zero_left a := (firstComponentMotion T v a.1).apply_zero a.2
  map_one_left a := (firstComponentMotion T v a.1).apply_one a.2

end Poincare4D.ActualMitosis
