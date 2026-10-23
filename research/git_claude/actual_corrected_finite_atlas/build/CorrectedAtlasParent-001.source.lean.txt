import CorrectedBoundaryMain

/-!
# CL-ACTUAL-CORRECTED-FINITE-ATLAS: actual common parent coordinates

The parent leg of `CorrectedNext` is the literal EXPLICIT periodic tube (`explicitAttachMap`). The canonical finite atlas
is built around the OLD chosen tube `BoundaryPeriodicTube.tube`; the two tubes are NOT identified. Both are open
embeddings into the SAME inward-collar side of the single-generator plumbing, so each gets genuine 4D collar
coordinates through the SAME `GlobalPlumbingInwardCollar.collarToSpace`.

One common coordinate box `loopCircle × ball(ρ) × Time`, with `ρ > normalRadius`, maps by two radial scalings:
- into the OLD single-generator parent (canonical `ActualAttachmentEdge.parentCoordinates`);
- into the explicit parent, lifted through the existing common open quotient coordinates of `FiniteKinkPlumbing.Space`.
The whole closed attaching torus, rim included, is in the box. The marks are the canonical old parent mark and the
literal explicit parent mark (`parentMark (explicitAttachMap …)`). Boundary on both sides is exactly `time = 0`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedFiniteAtlasParent
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open LocalPlumbingInwardCollar (Time zeroTime)
open FiniteKinkGeneratorTubes (CommonSpace oldMap actualMap)

/-! ## Collar coordinates on the EXPLICIT periodic tube (single generator) -/
section Single
variable (negative : Bool)

abbrev ExplRaw := loopCircle × ball (0:Plane) (ExplicitPeriodicTube.radius negative)

def explSideSet : Set (ExplRaw negative) :=
  {p | (ExplicitPeriodicTube.interiorTube negative p : Space negative) ∉
    range (GlobalPlumbingCollar.collar negative)}

theorem isOpen_explSideSet : IsOpen (explSideSet negative) :=
  (GlobalPlumbingCollar.isClosedEmbedding_collar negative).isClosed_range.isOpen_compl.preimage
    (continuous_subtype_val.comp (ExplicitPeriodicTube.isOpenEmbedding_interiorTube negative).continuous)

abbrev ExplSource := explSideSet negative

def explBoundaryCoordinates (p : ExplSource negative) : GlobalPlumbingInwardCollar.Side negative :=
  ⟨ExplicitPeriodicTube.interiorTube negative p.1,
    (ExplicitPeriodicTube.interiorTube negative p.1).2,p.2⟩

theorem isOpenEmbedding_explBoundaryCoordinates :
    IsOpenEmbedding (explBoundaryCoordinates negative) :=
  IsOpenEmbedding.of_comp _ (ActualAttachmentEdge.isOpenEmbedding_sideToBoundary negative)
    ((ExplicitPeriodicTube.isOpenEmbedding_interiorTube negative).comp
      (isOpen_explSideSet negative).isOpenEmbedding_subtypeVal)

def explParentCoordinates : ExplSource negative × Time → Space negative :=
  GlobalPlumbingInwardCollar.collarToSpace negative ∘ Prod.map (explBoundaryCoordinates negative) id

theorem isOpenEmbedding_explParentCoordinates : IsOpenEmbedding (explParentCoordinates negative) :=
  (GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace negative).comp
    ((isOpenEmbedding_explBoundaryCoordinates negative).prodMap IsOpenEmbedding.id)

theorem explParentCoordinates_mem_boundary_iff (q : ExplSource negative × Time) :
    explParentCoordinates negative q ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ↔ (q.2:ℝ)=0 :=
  ActualAttachmentBoundary.inwardCollar_mem_boundary_iff negative _

theorem explParentCoordinates_zero (p : ExplSource negative) :
    explParentCoordinates negative (p,zeroTime) = (ExplicitPeriodicTube.interiorTube negative p.1 : Space negative) :=
  GlobalPlumbingInwardCollar.collarToSpace_zero negative (explBoundaryCoordinates negative p)

end Single

/-! ## The common coordinate box of generator `k` -/
variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {count : Fin n → ℕ}

def ratioOld : ℝ := BoundaryProtectedTube.radius (sign k) / normalRadius
def ratioNew : ℝ := ExplicitFiniteGeneratorTubes.radius sign k / normalRadius

theorem ratioOld_pos : 0 < ratioOld sign k :=
  div_pos (BoundaryProtectedTube.radius_pos (sign k)) (by norm_num)
theorem ratioNew_pos : 0 < ratioNew sign k :=
  div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) (by norm_num)

/-- One common normal radius beyond `normalRadius` for which BOTH scaled disks stay in their open tube sources. -/
def rho : ℝ := min (BoundaryPeriodicTube.radius (sign k) / ratioOld sign k)
  (ExplicitPeriodicTube.radius (sign k) / ratioNew sign k)

theorem normalRadius_lt_rho : normalRadius < rho sign k := by
  have h1 : BoundaryProtectedTube.radius (sign k) < BoundaryPeriodicTube.radius (sign k) :=
    BoundaryProtectedTube.radius_lt (sign k)
  have h2 : ExplicitFiniteGeneratorTubes.radius sign k < ExplicitPeriodicTube.radius (sign k) :=
    (ExplicitFiniteGeneratorTubes.radius_lt sign k).trans (ExplicitProtectedTube.radius_lt (sign k))
  have hN : (0:ℝ) < normalRadius := by norm_num
  apply lt_min
  · rw [lt_div_iff₀ (ratioOld_pos sign k), ratioOld, mul_div_cancel₀ _ hN.ne']
    exact h1
  · rw [lt_div_iff₀ (ratioNew_pos sign k), ratioNew, mul_div_cancel₀ _ hN.ne']
    exact h2

abbrev CoordA := loopCircle × ball (0:Plane) (rho sign k)

def scaleBall {r R c : ℝ} (h : ∀ x : ball (0:Plane) r, c • (x:Plane) ∈ ball (0:Plane) R) :
    ball (0:Plane) r → ball (0:Plane) R := fun x => ⟨c • (x:Plane),h x⟩

theorem isOpenEmbedding_scaleBall {r R c : ℝ} (hc : 0 < c)
    (h : ∀ x : ball (0:Plane) r, c • (x:Plane) ∈ ball (0:Plane) R) : IsOpenEmbedding (scaleBall h) := by
  have hs : IsOpenEmbedding (fun x : ball (0:Plane) r => c • (x:Plane)) :=
    (Homeomorph.smulOfNeZero c hc.ne').isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal
  exact TwoKinkAtlas.isOpenEmbedding_intoSubset _ hs _ _

theorem oldScale_mem (x : ball (0:Plane) (rho sign k)) :
    ratioOld sign k • (x:Plane) ∈ ball (0:Plane) (BoundaryPeriodicTube.radius (sign k)) := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (ratioOld_pos sign k)]
  have := (mem_ball_zero_iff.mp x.2).trans_le (min_le_left _ _)
  rwa [lt_div_iff₀ (ratioOld_pos sign k),mul_comm] at this

theorem newScale_mem (x : ball (0:Plane) (rho sign k)) :
    ratioNew sign k • (x:Plane) ∈ ball (0:Plane) (ExplicitPeriodicTube.radius (sign k)) := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (ratioNew_pos sign k)]
  have := (mem_ball_zero_iff.mp x.2).trans_le (min_le_right _ _)
  rwa [lt_div_iff₀ (ratioNew_pos sign k),mul_comm] at this

def oldRaw : CoordA sign k → ActualAttachmentEdge.RawTubeSource (sign k) :=
  Prod.map id (scaleBall (oldScale_mem sign k))

def newRaw : CoordA sign k → ExplRaw (sign k) :=
  Prod.map id (scaleBall (newScale_mem sign k))

theorem isOpenEmbedding_oldRaw : IsOpenEmbedding (oldRaw sign k) :=
  IsOpenEmbedding.id.prodMap (isOpenEmbedding_scaleBall (ratioOld_pos sign k) _)

theorem isOpenEmbedding_newRaw : IsOpenEmbedding (newRaw sign k) :=
  IsOpenEmbedding.id.prodMap (isOpenEmbedding_scaleBall (ratioNew_pos sign k) _)

def coordBSet : Set (CoordA sign k) :=
  {u | oldRaw sign k u ∈ ActualAttachmentEdge.tubeSideSet (sign k) ∧ newRaw sign k u ∈ explSideSet (sign k)}

theorem isOpen_coordBSet : IsOpen (coordBSet sign k) :=
  ((ActualAttachmentEdge.isOpen_tubeSideSet (sign k)).preimage (isOpenEmbedding_oldRaw sign k).continuous).inter
    ((isOpen_explSideSet (sign k)).preimage (isOpenEmbedding_newRaw sign k).continuous)

abbrev CoordB := coordBSet sign k

def oldSide (u : CoordB sign k) : ActualAttachmentEdge.TubeSource (sign k) := ⟨oldRaw sign k u.1,u.2.1⟩
def newSide (u : CoordB sign k) : ExplSource (sign k) := ⟨newRaw sign k u.1,u.2.2⟩

theorem isOpenEmbedding_oldSide : IsOpenEmbedding (oldSide sign k) :=
  IsOpenEmbedding.of_comp _ (ActualAttachmentEdge.isOpen_tubeSideSet (sign k)).isOpenEmbedding_subtypeVal
    ((isOpenEmbedding_oldRaw sign k).comp (isOpen_coordBSet sign k).isOpenEmbedding_subtypeVal)

theorem isOpenEmbedding_newSide : IsOpenEmbedding (newSide sign k) :=
  IsOpenEmbedding.of_comp _ (isOpen_explSideSet (sign k)).isOpenEmbedding_subtypeVal
    ((isOpenEmbedding_newRaw sign k).comp (isOpen_coordBSet sign k).isOpenEmbedding_subtypeVal)

def newPoint (q : CoordB sign k × Time) : Σ j,Space (sign j) :=
  ⟨k,explParentCoordinates (sign k) (newSide sign k q.1,q.2)⟩

theorem continuous_newPoint : Continuous (newPoint sign k) :=
  continuous_sigmaMk.comp ((isOpenEmbedding_explParentCoordinates (sign k)).continuous.comp
    ((isOpenEmbedding_newSide sign k).continuous.prodMap continuous_id))

def coordCSet : Set (CoordB sign k × Time) := {q | newPoint sign k q ∈ range (oldMap sign)}

theorem isOpen_coordCSet : IsOpen (coordCSet sign k) :=
  (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).isOpen_range.preimage (continuous_newPoint sign k)

abbrev CoordC := coordCSet sign k

/-- Old chosen-tube collar coordinates (the canonical single-generator model). -/
def commonOld (q : CoordC sign k) : Space (sign k) :=
  ActualAttachmentEdge.parentCoordinates (sign k) (oldSide sign k q.1.1,q.1.2)

/-- Explicit-tube collar coordinates (the actual corrected parent, before the common quotient lift). -/
def commonNewSingle (q : CoordC sign k) : Space (sign k) :=
  explParentCoordinates (sign k) (newSide sign k q.1.1,q.1.2)

theorem isOpenEmbedding_commonOld : IsOpenEmbedding (commonOld sign k) :=
  (ActualAttachmentEdge.isOpenEmbedding_parentCoordinates (sign k)).comp
    (((isOpenEmbedding_oldSide sign k).prodMap IsOpenEmbedding.id).comp
      (isOpen_coordCSet sign k).isOpenEmbedding_subtypeVal)

theorem isOpenEmbedding_commonNewSingle : IsOpenEmbedding (commonNewSingle sign k) :=
  (isOpenEmbedding_explParentCoordinates (sign k)).comp
    (((isOpenEmbedding_newSide sign k).prodMap IsOpenEmbedding.id).comp
      (isOpen_coordCSet sign k).isOpenEmbedding_subtypeVal)

/-! ### The common mark of the whole closed attaching torus (including its rim) -/

def markA (m : ℕ) (a : FiniteKinkPorts.OuterTorus m) : CoordA sign k :=
  (FiniteOuterCoordinates.circleCoordinate m a.1,⟨(a.2:Plane),mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp a.2.2).trans_lt (normalRadius_lt_rho sign k))⟩)

theorem oldRaw_markA (m : ℕ) (a : FiniteKinkPorts.OuterTorus m) :
    oldRaw sign k (markA sign k m a) =
      (ActualAttachmentEdge.tubeMark (sign k) (FiniteKinkAttachmentAtlas.oldTorus m a)).val :=
  Prod.ext (FiniteKinkAttachmentAtlas.oldTorus_angle m a).symm (Subtype.ext rfl)

theorem newScale_mark_mem (m : ℕ) (a : FiniteKinkPorts.OuterTorus m) :
    ratioNew sign k • (a.2:Plane) ∈ closedBall (0:Plane) (ExplicitProtectedTube.radius (sign k)) := by
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (ratioNew_pos sign k)]
  have h1 := mem_closedBall_zero_iff.mp a.2.2
  have h2 : ratioNew sign k * normalRadius = ExplicitFiniteGeneratorTubes.radius sign k :=
    div_mul_cancel₀ _ (by norm_num)
  calc ratioNew sign k * ‖(a.2:Plane)‖ ≤ ratioNew sign k * normalRadius :=
        mul_le_mul_of_nonneg_left h1 (ratioNew_pos sign k).le
    _ = _ := h2
    _ ≤ _ := (ExplicitFiniteGeneratorTubes.radius_lt sign k).le

theorem newRaw_markA_mem (m : ℕ) (a : FiniteKinkPorts.OuterTorus m) :
    newRaw sign k (markA sign k m a) ∈ explSideSet (sign k) :=
  ExplicitProtectedTube.tube_avoids_collar (sign k)
    (FiniteOuterCoordinates.circleCoordinate m a.1,⟨_,newScale_mark_mem sign k m a⟩)

def markB (m : ℕ) (a : FiniteKinkPorts.OuterTorus m) : CoordB sign k :=
  ⟨markA sign k m a,by
    refine ⟨?_,newRaw_markA_mem sign k m a⟩
    rw [oldRaw_markA]
    exact (ActualAttachmentEdge.tubeMark (sign k) (FiniteKinkAttachmentAtlas.oldTorus m a)).2⟩

theorem newPoint_mark (a : FiniteKinkPorts.OuterTorus (count k)) :
    newPoint sign k (markB sign k (count k) a,zeroTime) =
      ExplicitFiniteGeneratorTubes.oldTube sign k (FiniteOuterCoordinates.torusCoordinates (count k)
        (ExplicitFiniteGeneratorTubes.radius sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k) a) := by
  change (⟨k,explParentCoordinates (sign k) (newSide sign k (markB sign k (count k) a),zeroTime)⟩ :
    Σ j,Space (sign j)) = _
  rw [explParentCoordinates_zero]
  rfl

def markC (a : FiniteKinkPorts.OuterTorus (count k)) : CoordC sign k :=
  ⟨(markB sign k (count k) a,zeroTime),by
    change newPoint sign k (markB sign k (count k) a,zeroTime) ∈ range (oldMap sign)
    rw [newPoint_mark]
    exact ExplicitFiniteGeneratorTubes.oldTube_mem_common sign k _⟩

/-! ## All generators: the common parent coordinates -/

abbrev ParentCommon := Σ k : Fin n,CoordC sign k

def parentOldSigma (p : ParentCommon sign) : Σ j,Space (sign j) := ⟨p.1,commonOld sign p.1 p.2⟩
def parentNewPoint (p : ParentCommon sign) : Σ j,Space (sign j) := ⟨p.1,commonNewSingle sign p.1 p.2⟩

theorem isOpenEmbedding_parentOldSigma : IsOpenEmbedding (parentOldSigma sign) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n) (fun k => CoordC sign k) (fun k => Space (sign k)) id
    (fun k => commonOld sign k))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr (fun k => isOpenEmbedding_commonOld sign k)

theorem isOpenEmbedding_parentNewPoint : IsOpenEmbedding (parentNewPoint sign) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n) (fun k => CoordC sign k) (fun k => Space (sign k)) id
    (fun k => commonNewSingle sign k))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr (fun k => isOpenEmbedding_commonNewSingle sign k)

theorem parentNewPoint_mem (p : ParentCommon sign) : parentNewPoint sign p ∈ range (oldMap sign) := p.2.2

/-- The genuine lift into the existing common open quotient coordinates of the finite parent. -/
def parentCoordinates (p : ParentCommon sign) : CommonSpace sign :=
  (ExplicitFiniteGeneratorTubes.oldRangeHomeomorph sign).symm ⟨parentNewPoint sign p,parentNewPoint_mem sign p⟩

theorem parentCoordinates_spec (p : ParentCommon sign) :
    oldMap sign (parentCoordinates sign p) = parentNewPoint sign p :=
  congrArg Subtype.val ((ExplicitFiniteGeneratorTubes.oldRangeHomeomorph sign).apply_symm_apply _)

theorem isOpenEmbedding_parentCoordinates : IsOpenEmbedding (parentCoordinates sign) :=
  (ExplicitFiniteGeneratorTubes.oldRangeHomeomorph sign).symm.isOpenEmbedding.comp
    (TwoKinkAtlas.isOpenEmbedding_intoSubset (parentNewPoint sign)
      (isOpenEmbedding_parentNewPoint sign) (range (oldMap sign)) (parentNewPoint_mem sign))

/-- The actual corrected parent map: into the literal finite parent `FiniteKinkPlumbing.Space sign`. -/
def parentNewMap : ParentCommon sign → FiniteKinkPlumbing.Space sign := actualMap sign ∘ parentCoordinates sign

theorem isOpenEmbedding_parentNewMap : IsOpenEmbedding (parentNewMap sign) :=
  (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).comp (isOpenEmbedding_parentCoordinates sign)

variable (count : Fin n → ℕ)

def parentCommonMark (a : FiniteKinkMarkedAttachment.Trace count) : ParentCommon sign :=
  ⟨a.1,markC sign a.1 a.2⟩

/-- The OLD side of the common mark is the canonical old single-generator parent mark. -/
theorem parentOldSigma_mark (a : FiniteKinkMarkedAttachment.Trace count) :
    parentOldSigma sign (parentCommonMark sign count a) = FiniteKinkAttachmentAtlas.oldParentMark sign count a := by
  change (⟨a.1,ActualAttachmentEdge.parentCoordinates (sign a.1)
    (oldSide sign a.1 (markB sign a.1 (count a.1) a.2),zeroTime)⟩ : Σ j,Space (sign j)) =
      ⟨a.1,BoundaryTubeMarking.attachMap (sign a.1) (FiniteKinkAttachmentAtlas.oldTorus (count a.1) a.2)⟩
  apply congrArg (Sigma.mk a.1)
  rw [← ActualAttachmentEdge.parentCoordinates_mark]
  apply congrArg (ActualAttachmentEdge.parentCoordinates (sign a.1))
  exact Prod.ext (Subtype.ext (oldRaw_markA sign a.1 (count a.1) a.2)) rfl

/-- The NEW side of the common mark is the literal explicit parent mark. -/
theorem parentNewMap_mark (a : FiniteKinkMarkedAttachment.Trace count) :
    parentNewMap sign (parentCommonMark sign count a) =
      FiniteKinkMarkedAttachment.parentMark (CoreFramedTubeBridge.explicitAttachMap sign count) a := by
  change actualMap sign (parentCoordinates sign (parentCommonMark sign count a)) =
    actualMap sign (ExplicitFiniteGeneratorTubes.coordinateLift sign a.1
      (FiniteOuterCoordinates.torusCoordinates (count a.1) (ExplicitFiniteGeneratorTubes.radius sign a.1)
        (ExplicitFiniteGeneratorTubes.radius_pos sign a.1) a.2))
  apply congrArg (actualMap sign)
  apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
  rw [parentCoordinates_spec,ExplicitFiniteGeneratorTubes.coordinateLift_spec]
  exact newPoint_mark sign a.1 a.2

/-- Whole-source boundary correspondence of the two parent maps: both are `time = 0`. -/
theorem parent_boundary_iff (p : ParentCommon sign) :
    parentOldSigma sign p ∈ FiniteKinkGeneratorTubes.modelBoundary sign ↔
      parentNewMap sign p ∈ FiniteKinkBoundary.boundarySet sign := by
  change commonOld sign p.1 p.2 ∈ GlobalPlumbingBoundaryDefs.boundarySet (sign p.1) ↔
    actualMap sign (parentCoordinates sign p) ∈ FiniteKinkBoundary.boundarySet sign
  rw [FiniteKinkGeneratorTubes.actualMap_mem_boundary_iff,parentCoordinates_spec]
  change _ ↔ explParentCoordinates (sign p.1) (newSide sign p.1 p.2.1.1,p.2.1.2) ∈
    GlobalPlumbingBoundaryDefs.boundarySet (sign p.1)
  rw [explParentCoordinates_mem_boundary_iff]
  exact ActualAttachmentBoundary.parentCoordinates_mem_boundary_iff (sign p.1) _

end Poincare4D.ActualCorrectedFiniteAtlasParent
