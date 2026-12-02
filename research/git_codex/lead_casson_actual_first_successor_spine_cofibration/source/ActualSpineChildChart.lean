import ActualFirstSuccessorComposite
import Poincare4D.MappingCylinderFreeEndHEP

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient portRadius normalRadius)
open GlobalPlumbingInteriorCharts (localSource localLift realization_localLift)
open FiniteKinkCoreGraph (AxisInterval axisInclusion PinchedInterval centerParameter centerParameter_value)
open FiniteKinkFundamentalGroup (quotientMap)
open FiniteKinkParentReplacement (inclusion)
open FiniteChildrenCollarAbsorption (outerMap absorption)
open CassonDesignRealization.ArbitraryTree (nodeBlock block disjoint_regions isClosedEmbedding_nodeBlock)

variable (T : LevelTree) (v : Vertex T 6)

private theorem physicalChildren_injective :
    Injective (fun a : FirstChildren T v => branchBlock T v (le_refl 1) a.1 a.2) := by
  rintro ⟨w,p⟩ ⟨u,q⟩ h
  have hc : nodeBlock T 7 w.val p = nodeBlock T 7 u.val q :=
    congrArg (fun x : Branch T v 1 => x.val.val) h
  have hw : w = u := by
    apply Subtype.ext
    by_contra he
    exact disjoint_left.mp (disjoint_regions T 7 he) ⟨block _ p,rfl⟩ ⟨block _ q,hc.symm⟩
  subst u
  exact congrArg (Sigma.mk w) ((isClosedEmbedding_nodeBlock T 7 w.val).injective hc)

private theorem physicalCylinderCell_injective :
    Injective (cell (outerMap (FirstSign T v)) (firstParentMark T v)) := by
  intro x y h
  apply (absorption (FirstSign T v)).injective
  apply physicalChildren_injective T v
  exact (firstSpanHomeomorph_cell T v x).symm.trans
    ((congrArg (firstSpanHomeomorph T v) h).trans (firstSpanHomeomorph_cell T v y))

private theorem outerMap_closed :
    IsClosedEmbedding (outerMap (FirstSign T v)) :=
  (outerMap (FirstSign T v)).continuous.isClosedEmbedding
    (FiniteKinkMarkedAttachment.injective_childMark (FirstSign T v))

private theorem physicalParentMark_injective : Injective (firstParentMark T v) := by
  let i := outerMap (FirstSign T v)
  let f := firstParentMark T v
  intro a b h
  apply (MappingCylinderFreeEndHEP.isClosedEmbedding_freeEnd i (outerMap_closed T v)).injective
  apply physicalCylinderCell_injective T v
  change cell i f (freeEnd i a) = cell i f (freeEnd i b)
  rw [DoubleCylinderHomotopyEquiv.seam,DoubleCylinderHomotopyEquiv.seam,h]

variable (w : BranchVertex T v 1) (k : Fin (FirstCount T v w))

private def localChildFamily : C(localSource,FirstChildren T v) :=
  ⟨fun p => ⟨w,FiniteNormalGerms.localChart (FirstSign T v w) k p⟩,
    continuous_sigmaMk.comp (FiniteNormalGerms.isOpenEmbedding_localChart (FirstSign T v w) k).continuous⟩

private theorem localChildFamily_offMark (p : localSource) :
    localChildFamily T v w k p ∉ range (outerMap (FirstSign T v)) := by
  rintro ⟨⟨u,a⟩,h⟩
  have hw : u = w := congrArg Sigma.fst h
  subst u
  have he : FiniteKinkPlumbing.outerMark (FirstSign T v w) a =
      FiniteKinkPlumbing.localInclusion (FirstSign T v w) k (localLift (FirstSign T v w k) p) :=
    eq_of_heq (Sigma.mk.inj h).2
  exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals (FirstSign T v w))
    ⟨a,rfl⟩ ⟨⟨k,localLift (FirstSign T v w k) p⟩,he.symm⟩

/-- The native open local plumbing chart transported by the accepted actual
physical child inclusion. The transport is topological. -/
def firstChildPinchChart : C(localSource,Branch T v 1) :=
  ⟨fun p => firstInnerChild T v (localChildFamily T v w k p),
    (firstSpanHomeomorph T v).continuous.comp
      ((cell (outerMap (FirstSign T v)) (firstParentMark T v)).continuous.comp
        ((mappingCylinderOriginal (outerMap (FirstSign T v))).continuous.comp
          (localChildFamily T v w k).continuous))⟩

theorem firstChildPinchChart_openEmbedding :
    IsOpenEmbedding (firstChildPinchChart T v w k) := by
  let i := outerMap (FirstSign T v)
  let f := firstParentMark T v
  let e : localSource → {x : FirstChildren T v // x ∉ range i} :=
    fun p => ⟨localChildFamily T v w k p,localChildFamily_offMark T v w k p⟩
  have hlocal : IsOpenEmbedding (localChildFamily T v w k) :=
    IsOpenEmbedding.sigmaMk.comp (FiniteNormalGerms.isOpenEmbedding_localChart (FirstSign T v w) k)
  have he : IsOpenEmbedding e := by
    apply IsOpenEmbedding.of_comp e
      (outerMap_closed T v).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact hlocal
  let z := AdjunctionOffTrace.parentAwayMap (fun a : FirstTrace T v => (a,(0:I))) i ∘ e
  have hz : IsOpenEmbedding z :=
    (AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (fun a : FirstTrace T v => (a,(0:I))) i
      (fun _ _ h => congrArg Prod.fst h) (outerMap_closed T v).isClosed_range).comp he
  have hfree : IsClosedEmbedding (freeEnd i) :=
    MappingCylinderFreeEndHEP.isClosedEmbedding_freeEnd i (outerMap_closed T v)
  let z' : localSource → {x : MappingCylinder i // x ∉ range (freeEnd i)} := fun p => ⟨z p,by
    rintro ⟨a,h⟩
    change mappingCylinderProduct i (a,1) = mappingCylinderOriginal i (localChildFamily T v w k p) at h
    obtain ⟨b,hb,_⟩ := (adjunction_cell_eq_lower_iff (fun a : FirstTrace T v => (a,(0:I))) i
      (outerMap_closed T v).injective (a,(1:I)) (localChildFamily T v w k p)).mp h
    exact entryOne_ne_zero (congrArg Prod.snd hb).symm⟩
  have hz' : IsOpenEmbedding z' := by
    apply IsOpenEmbedding.of_comp z'
      hfree.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact hz
  exact (firstSpanHomeomorph T v).isOpenEmbedding.comp
    ((AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (freeEnd i) f
      (physicalParentMark_injective T v) hfree.isClosed_range).comp hz')

/-- Four signed rays in the real coordinate planes at a native child pinch.
The variable is signed displacement from the actual center parameter. -/
def firstChildPinchCoord (w₀ : BranchVertex T v 1) (k₀ : Fin (FirstCount T v w₀))
    (b : Bool) (u : ℝ) : Ambient :=
  if b then KinkyPlumbing.signedSwap (FirstSign T v w₀ k₀) ((u:ℂ),0) else ((u:ℂ),0)

theorem firstChildPinchCoord_real (b : Bool) (u : ℝ) :
    firstChildPinchCoord T v w k b u = if b then (0,(u:ℂ)) else ((u:ℂ),0) := by
  have ht (negative : Bool) : KinkyPlumbing.planeTwist negative (u:ℂ) = (u:ℂ) := by
    cases negative <;> simp [KinkyPlumbing.planeTwist]
  cases b <;> simp [firstChildPinchCoord,KinkyPlumbing.signedSwap_apply,ht]

private theorem firstChildPinchCoord_mem (b : Bool) (u : ℝ) (hu : |u| < normalRadius) :
    firstChildPinchCoord T v w k b u ∈ localSource := by
  rw [firstChildPinchCoord_real]
  have hp : |u| < portRadius := hu.trans (by norm_num)
  have hr : (0:ℝ) < portRadius := by norm_num
  cases b
  · exact Or.inl ⟨by simpa using hp,by simp⟩
  · exact Or.inr ⟨by simp,by simpa using hp⟩

/-- Exact graph point in the transported chart for each of the two original
sheets and both signs of displacement. -/
theorem firstChildGraph_pinch_read (b : Bool) (a : AxisInterval (FirstCount T v w))
    (ha : |(a:ℝ) - (centerParameter (k,b):ℝ)| < normalRadius) :
    firstSuccessorComplexMap T v
      (firstSuccessorGraphCell T v ⟨w,quotientMap _ a⟩) =
    firstChildPinchChart T v w k
      ⟨firstChildPinchCoord T v w k b ((a:ℝ) - (centerParameter (k,b):ℝ)),
        firstChildPinchCoord_mem T v w k b _ ha⟩ := by
  let g := FirstSign T v w
  let x := axisInclusion (FirstCount T v w) a
  have hx : x ∈ FiniteKinkCore.holePiece (k,b) := by
    change dist ((a:ℝ):ℂ) (FiniteKinkPorts.center (k,b)) ≤ portRadius
    rw [FiniteKinkPorts.center,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      ← centerParameter_value]
    exact ha.le.trans (by norm_num)
  have hcore : inclusion g (quotientMap _ a) = FiniteKinkCore.coreDisk g x :=
    FiniteKinkHomotopyType.inverse_quotient_mk g a
  change firstInnerChild T v ⟨w,inclusion g (quotientMap _ a)⟩ = _
  rw [hcore,FiniteKinkCore.core_on_holePiece g (k,b) ⟨x,hx⟩]
  apply congrArg (firstInnerChild T v)
  apply congrArg (Sigma.mk w)
  change FiniteKinkPlumbing.localInclusion g k (GlobalPlumbingCore.localAxis (g k) b
      (FiniteKinkCore.holeCoordinate (k,b) ⟨x,hx⟩)) =
    FiniteKinkPlumbing.localInclusion g k (localLift (g k) _)
  apply congrArg (FiniteKinkPlumbing.localInclusion g k)
  apply GlobalPlumbingCore.injective_closedRealization (g k)
  rw [GlobalPlumbingCore.localAxis_realization,realization_localLift]
  have h : ((FiniteKinkCore.holeCoordinate (k,b) ⟨x,hx⟩ : GlobalPlumbingCore.SmallDisk) : ℂ) =
      (((a:ℝ) - (centerParameter (k,b):ℝ)):ℝ) := by
    change ((a:ℝ):ℂ) - FiniteKinkPorts.center (k,b) = _
    rw [FiniteKinkPorts.center,centerParameter_value,Complex.ofReal_sub]
  rw [h]
  rfl

end Poincare4D.ActualMitosis
