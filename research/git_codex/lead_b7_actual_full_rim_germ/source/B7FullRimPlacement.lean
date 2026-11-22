import B7FullRimProperties
import B7Theorem42ActualPlacement

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7FullRim

open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 (Stage GeometricTower rootMark blockIn)
open GlobalSelfPlumbing (Ambient normalRadius)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression B7RimGerm B7Theorem42Actual
open SSRimCharts (polar norm_polar)

/-- The exact original host collar used by the accepted topological placement. -/
def placementHostCollar (Q : LevelTree) (a : PortIndex Q 0) :
    SeamCollar (certifiedCollars Q).base (originalPortSeam Q 2 a) :=
  (certifiedCollars Q).seam (originalPortSeam Q 2 a)

private theorem originalPort_parentMark (Q : LevelTree) (a : PortIndex Q 0)
    (t : FiniteKinkPorts.OuterTorus (originalPortSeam Q 2 a).count) :
    (originalPortSeam Q 2 a).parentMark t = hostAttach Q a t := by
  let s := originalPortSeam Q 2 a
  let w := (Q.children 0).symm a
  have read (p : PortIndex Q 0) (hp : Q.children 0 w = p) :
      s.parentMark t = hostAttach Q p (castTorus (show s.count = childCount Q 0 p by
        rw [← hp]
        unfold childCount
        rw [Equiv.symm_apply_apply]
        rfl) t) := by
    subst p
    unfold SeamIndex.parentMark hostAttach
    rw [B7GraftSource.explicitAttachMap_cast]
    rfl
  exact read a ((Q.children 0).apply_symm_apply a)

private theorem cast_phase {k l : ℕ} (h : k = l) (a : FiniteKinkPorts.OuterTorus k) :
    FiniteOuterCoordinates.circleCoordinate l (castTorus h a).1 =
      FiniteOuterCoordinates.circleCoordinate k a.1 := by
  cases h
  rfl

private theorem cast_normal {k l : ℕ} (h : k = l) (a : FiniteKinkPorts.OuterTorus k) :
    ((castTorus h a).2 : ℂ) = a.2.val := by
  cases h
  rfl

variable (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)
  {B' : StageBase (B7GraftSource.theorem42Tree h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))

/-- The exact common radius for the full rim in the accepted original host. -/
abbrev placedRadius : ℝ := (originalPortSeam Q 2 a).delta / 2

omit h41 G pin C' in
theorem placedRadius_pos : 0 < placedRadius a := by
  have h := lt_trans (placementHostCollar Q a).ε_pos (placementHostCollar Q a).ε_lt
  dsimp [placedRadius]
  linarith

omit h41 G pin C' in
theorem placedRadius_lt : placedRadius a < (originalPortSeam Q 2 a).delta := by
  have h := lt_trans (placementHostCollar Q a).ε_pos (placementHostCollar Q a).ε_lt
  dsimp [placedRadius]
  linarith

/-- The one full phase-angle germ on the actual source and the original placed host. -/
def placedFullMap : C(fullDomain C' (placementHostCollar Q a) (placedRadius a) 1, Stage Q 3) :=
  fullMap C' (placementHostCollar Q a) (placedRadius a) 1 one_ne_zero

theorem placedFullMap_embedding : IsEmbedding (placedFullMap h41 G pin a C') :=
  fullMap_embedding C' (placementHostCollar Q a) (placedRadius a) 1 one_ne_zero

/-- At the rim itself, the full-rim map and the already placed topological tower
have the same original host value. -/
theorem placedFullMap_eq_placement_on_rim (τ θ : ℝ) :
    let z := C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ)
    placedFullMap h41 G pin a C' ⟨z, fullDomain_contains_rim C' (placementHostCollar Q a)
      (placedRadius a) 1 (placedRadius_pos a) (placedRadius_lt a) τ θ⟩ =
      (actualPlacement h41 G pin).I.into z := by
  dsimp only
  let T := ChildTree h41 G pin
  let s' := graftPortSeam Q T 2 a
  let s := originalPortSeam Q 2 a
  let C := placementHostCollar Q a
  let r := placedRadius a
  let q := B7RimGerm.rimPoint s'.delta τ θ
  let p := B7RimGerm.rimPoint r τ θ
  change fullMap C' C r 1 one_ne_zero ⟨C'.Γ q,
    fullDomain_contains_rim C' C r 1 (placedRadius_pos a) (placedRadius_lt a) τ θ⟩ =
      (actualPlacement h41 G pin).I.into (C'.Γ q)
  rw [fullMap_center C' C τ θ r 1 (placedRadius_pos a) (placedRadius_lt a)]
  have hq := rimPoint_mem C' τ θ
  have hD : 0 < s'.delta := lt_trans C'.ε_pos C'.ε_lt
  have hqnorm : ‖q.2‖ = s'.delta := norm_polar hD.le θ
  obtain ⟨u,huPhase,huNormal,hu⟩ := C'.seam q hq.1.1 (Complex.ofReal_im τ) hqnorm.le
  have hp : p ∈ seamModel s.delta C.ε := by
    have hw := (rimCoordinates_mem_window C τ θ r 1 (placedRadius_pos a) (placedRadius_lt a)).2
    change forward r 1 (rimCoordinates τ θ) ∈ SSLeafCrossing.crossingSrc C τ at hw
    rw [forward_rimCoordinates] at hw
    exact (SSLeafCrossing.crossingSrc_model C τ hw).1
  have hpnorm : ‖p.2‖ = r := norm_polar (placedRadius_pos a).le θ
  obtain ⟨v,hvPhase,hvNormal,hv⟩ := C.seam p hp (Complex.ofReal_im τ)
    (hpnorm.trans_le (placedRadius_lt a).le)
  let e := graftPortSeam_count Q T 2 a
  let t := castTorus e u
  have ht : C'.Γ q = B7GraftSource.into Q T a 2 (rootMark (T a) 2 t) := by
    have he := graftPortSeam_childMark Q T 2 a t
    change s'.childMark (castTorus e.symm (castTorus e u)) = _ at he
    rw [Row4Design.castTorus_symm] at he
    exact hu.trans he
  let b := castTorus (markCount h41 G pin a) t
  let b' := compressMark (half Q a) (half_pos Q a) (half_lt_one Q a) b
  have hphase : b'.1 = v.1 := by
    apply (FiniteOuterCoordinates.circleCoordinate (childCount Q 0 a)).injective
    change FiniteOuterCoordinates.circleCoordinate (childCount Q 0 a)
      (castTorus (markCount h41 G pin a) (castTorus e u)).1 =
      FiniteOuterCoordinates.circleCoordinate s.count v.1
    rw [cast_phase,cast_phase,huPhase,hvPhase]
    let phase : DifferentialGeometry.Topology.loopCircle := (τ : ℝ)
    change FiniteOuterCoordinates.circleCoordinate s'.count
        ((FiniteOuterCoordinates.circleCoordinate s'.count).symm phase) =
      FiniteOuterCoordinates.circleCoordinate s.count
        ((FiniteOuterCoordinates.circleCoordinate s.count).symm phase)
    exact ((FiniteOuterCoordinates.circleCoordinate s'.count).apply_symm_apply phase).trans
      ((FiniteOuterCoordinates.circleCoordinate s.count).apply_symm_apply phase).symm
  have hnormal : (b'.2 : ℂ) = v.2.val := by
    change (half Q a) • ((castTorus (markCount h41 G pin a) (castTorus e u)).2 : ℂ) = v.2.val
    rw [cast_normal,cast_normal,huNormal,hvNormal]
    change (half Q a) • ((normalRadius / s'.delta) • polar s'.delta θ) =
      (normalRadius / s.delta) • polar r θ
    rw [show s'.delta = s.delta from graftPortSeam_radius Q T 2 2 a]
    change (half Q a) • ((normalRadius / s.delta) • (s.delta • (Circle.exp θ : ℂ))) =
      (normalRadius / s.delta) • (r • (Circle.exp θ : ℂ))
    simp only [smul_smul]
    apply congrArg (fun k : ℝ => k • (Circle.exp θ : ℂ))
    dsimp [half,r,placedRadius,s]
    ring
  have hv' : C.Γ p = hostAttach Q a v :=
    (hv.trans (SSLeafCarrier.childMark_eq_parentMark Q 3 s v)).trans (originalPort_parentMark Q a v)
  have hb : b' = v := Prod.ext hphase (Subtype.ext hnormal)
  calc
    C.Γ p = hostAttach Q a v := hv'
    _ = hostAttach Q a b' := congrArg (hostAttach Q a) hb.symm
    _ = (actualPlacement h41 G pin).I.into (B7GraftSource.into Q T a 2 (rootMark (T a) 2 t)) :=
      ((actualPlacement h41 G pin).child_mark a t).symm
    _ = _ := congrArg (actualPlacement h41 G pin).I.into ht.symm

/-- A certified source collar is available on the same placed source tree. -/
def placementSourceCollar :
    SeamCollar (certifiedCollars (B7GraftSource.theorem42Tree h41 G pin)).base
      (graftPortSeam Q (ChildTree h41 G pin) 2 a) :=
  (certifiedCollars (B7GraftSource.theorem42Tree h41 G pin)).seam
    (graftPortSeam Q (ChildTree h41 G pin) 2 a)

/-- Concrete full-rim germ using the certified source and original host collars. -/
def certifiedPlacedFullMap :
    C(fullDomain (placementSourceCollar h41 G pin a) (placementHostCollar Q a) (placedRadius a) 1, Stage Q 3) :=
  placedFullMap h41 G pin a (placementSourceCollar h41 G pin a)

end Poincare4D.B7FullRim
