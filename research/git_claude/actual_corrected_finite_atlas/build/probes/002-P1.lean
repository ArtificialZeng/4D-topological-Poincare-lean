import CorrectedBoundaryMain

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
variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n)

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

end Poincare4D.ActualCorrectedFiniteAtlasParent
