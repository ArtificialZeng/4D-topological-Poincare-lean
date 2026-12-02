import B7BasedRoofGroupoids

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Based
open B7PositiveRoot B7PositiveFaceCover
open B7Roof (sign)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (rootVertex Q)))

def markPhase (e : Bool) : TorusPhases := portPhases (sign Q k) e nativeRimPort

def markTime (e : Bool) : ↥middle :=
  ⟨objectTime e,(overlapBand_subset e (objectTime_mem e)).2⟩

def vSlice (e : Bool) : C(TorusPhases,spaceV Q k) :=
  ⟨fun q => roofVRead Q k (q,markTime e),
    (roofVRead Q k).continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem vSlice_mark (e : Bool) : vSlice Q k e (markPhase Q k e) = vMark Q k e := rfl

theorem blend_band (u : I) {l r : ℝ} (t v : ↥(band l r)) : blend u t.val v.val ∈ band l r :=
  ⟨(lt_min t.2.1 v.2.1).trans_le (le_blend _ _ _ (min_le_left _ _) (min_le_right _ _)),
    (blend_le _ _ _ (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt t.2.2 v.2.2)⟩

def cutTime (u : I) : ↥middle :=
  ⟨blend u (markTime false).val (markTime true).val,
    blend_band u (markTime false) (markTime true)⟩

theorem continuous_cutTime : Continuous cutTime := by
  have h : Continuous (fun u : I => (u,((markTime false).val,(markTime true).val))) :=
    continuous_id.prodMk continuous_const
  exact (continuous_blend.comp h).subtype_mk _

def cutVertical : (vSlice Q k false).Homotopy (vSlice Q k true) where
  toFun z := roofVRead Q k (z.2,cutTime z.1)
  continuous_toFun := (roofVRead Q k).continuous.comp
    (continuous_snd.prodMk (continuous_cutTime.comp continuous_fst))
  map_zero_left q := by
    change roofVRead Q k (q,cutTime 0) = roofVRead Q k (q,markTime false)
    exact congrArg (fun t => roofVRead Q k (q,t)) (Subtype.ext (blend_zero _ _))
  map_one_left q := by
    change roofVRead Q k (q,cutTime 1) = roofVRead Q k (q,markTime true)
    exact congrArg (fun t => roofVRead Q k (q,t)) (Subtype.ext (blend_one _ _))

def cutVerticalPath (q : TorusPhases) :
    Path (vSlice Q k false q) (vSlice Q k true q) :=
  (cutVertical Q k).evalAt q

theorem cutVertical_original (q : TorusPhases) (u : I) :
    (cutVerticalPath Q k q u).val =
      positiveBoundaryRoofHomeo Q (actualVerticalEndPath (sign Q) k q (cutTime u).val) := by
  apply Subtype.ext
  rfl

def phasePath : Path (markPhase Q k false) (markPhase Q k true) := by
  let : PathConnectedSpace RimPort := rimPort_pathConnected
  let h := portPhasesHomeo (sign Q k) false
  let p := (PathConnectedSpace.joined (h.symm (markPhase Q k false))
    (h.symm (markPhase Q k true))).somePath
  exact (p.map h.continuous).cast (h.apply_symm_apply _).symm (h.apply_symm_apply _).symm

/-- The actual cut vertical path followed by phase adjustment along the upper slice. -/
def verticalVPath : Path (vMark Q k false) (vMark Q k true) :=
  ((cutVerticalPath Q k (markPhase Q k false)).trans
    ((phasePath Q k).map (vSlice Q k true).continuous)).cast
      (vSlice_mark Q k false).symm (vSlice_mark Q k true).symm

def vArrow : pR Q k false ⟶ pR Q k true := selectedClass (verticalVPath Q k)

theorem cutVertical_naturality {q : TorusPhases} (p : Path q q) :
    markedPathClass (p.map (vSlice Q k false).continuous) ≫ markedPathClass (cutVerticalPath Q k q) =
      markedPathClass (cutVerticalPath Q k q) ≫ markedPathClass (p.map (vSlice Q k true).continuous) :=
  Quotient.sound (Path.Homotopic.map_trans_evalAt (cutVertical Q k) p)

theorem originalVertical_naturality {q : TorusPhases} (p : Path q q) :
    (markedPathClass (verticalEndLoop (sign Q) k false p)) ≫
      markedPathClass (actualVerticalEndPath (sign Q) k q) =
    markedPathClass (actualVerticalEndPath (sign Q) k q) ≫
      markedPathClass (verticalEndLoop (sign Q) k true p) :=
  Quotient.sound (verticalEndSquare (sign Q) k p)

theorem signed_endpoint_ports (q : TorusPhases) :
    let b := sign Q k
    let R := GlobalSelfPlumbing.portRadius
    let r := GlobalSelfPlumbing.normalRadius
    let z := verticalEndPort b false q
    let w := verticalEndPort b true q
    ((z.1.val,z.2.val) = (R • q.1.val,r • q.2.val)) ∧
    ((w.1.val,w.2.val) = (R • KinkyPlumbing.planeTwist b q.2.val,
      r • KinkyPlumbing.planeTwist b q.1.val)) :=
  ⟨verticalEndPort_false_coordinates _ _,verticalEndPort_true_coordinates _ _⟩

end Poincare4D.B7Based
