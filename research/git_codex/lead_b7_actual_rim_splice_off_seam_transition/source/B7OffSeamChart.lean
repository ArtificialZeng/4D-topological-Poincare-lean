import B7OffSeamObstruction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3 (Stage GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead
open B7RimGerm (graftPortSeam originalPortSeam)
open B7FullRim (placedRadius)
open B7Thinning B7BBranch B7Theorem42Actual
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Ambient)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (logMap)
open SSLeafCrossing (crossingSrc crossingPatch crossing_source crossingSrc_model)
open SSRimCharts (norm_polar)
open B7SectorSplice (Scale Fits formula)

variable {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)

def oldCoordinates (τ : ℝ) (y : Stage Q 3) : Ambient :=
  ambientEquiv.symm (logMap ((crossingPatch (oldHost a) τ).half y).val)

omit h41 G pin in
theorem oldCoordinates_apply (τ : ℝ) {z : Ambient} (hz : z ∈ crossingSrc (oldHost a) τ) :
    oldCoordinates a τ ((oldHost a).Γ z) = z := by
  rw [oldCoordinates, SSRimCompat.crossing_apply_val _ _ hz,
    AmbientPatch.logMap_expMap,ContinuousLinearEquiv.symm_apply_apply]

omit h41 G pin in
theorem oldCoordinates_rep (τ : ℝ) {y : Stage Q 3} (hy : y ∈ (crossingPatch (oldHost a) τ).half.source) :
    oldCoordinates a τ y ∈ crossingSrc (oldHost a) τ ∧
      (oldHost a).Γ (oldCoordinates a τ y) = y := by
  rw [crossing_source] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [oldCoordinates_apply a τ hz]
  exact ⟨hz,rfl⟩

/-- An actual open room of the old placement where its original host chart
can be read. The room is selected using the full old map. -/
def rootRoom (τ : ℝ) : Set (Stage (OldSource h41 G pin) 3) :=
  oldMap h41 G pin ⁻¹' (crossingPatch (oldHost a) τ).half.source

theorem rootRoom_open (τ : ℝ) : IsOpen (rootRoom h41 G pin a τ) :=
  (crossingPatch (oldHost a) τ).half.open_source.preimage (oldMap h41 G pin).continuous

variable {B' : StageBase (OldSource h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))

theorem rootRoom_contains_rim (τ θ : ℝ) :
    C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ) ∈
      rootRoom h41 G pin a τ := by
  let z := B7RimGerm.rimPoint (placedRadius a) τ θ
  have hp := B7FullRim.placedRadius_pos a
  have hl := B7FullRim.placedRadius_lt a
  have hc : z ∈ crossingSrc (oldHost a) τ := by
    refine ⟨?_,?_,?_⟩
    · simpa [z,B7RimGerm.rimPoint] using (oldHost a).ε_pos
    · change ‖SSRimCharts.polar (placedRadius a) θ‖ < (originalPortSeam Q 2 a).delta
      rwa [norm_polar hp.le]
    · simp [z,B7RimGerm.rimPoint]
  have he := B7FullRim.placedFullMap_eq_placement_on_rim h41 G pin a C' τ θ
  dsimp only at he
  rw [B7FullRim.placedFullMap, B7FullRim.fullMap_center C' (oldHost a) τ θ (placedRadius a) 1 hp hl
    one_ne_zero] at he
  change oldMap h41 G pin _ ∈ (crossingPatch (oldHost a) τ).half.source
  rw [← he,crossing_source]
  exact ⟨z,hc,rfl⟩

omit h41 pin in
/-- Exact sign restriction for the old root in the host crossing. At
radii beyond the compressed mark the old root has strictly negative depth. -/
theorem old_root_crossing_sign {z : Ambient} {τ : ℝ}
    (hz : z ∈ crossingSrc (oldHost a) τ)
    (hR : (oldHost a).Γ z ∈ range (rootMap G (certifiedCollars Q))) :
    z.1.im ≤ 0 ∧ (placedRadius a < ‖z.2‖ → z.1.im < 0) := by
  have hm := (crossingSrc_model (oldHost a) τ hz).1
  have hd : z.1.im ≤ 0 := by
    by_contra h
    have hs : 0 < z.1.im := lt_of_not_ge h
    obtain ⟨k,rfl⟩ := rootPort_surjective Q a
    let C := oldHost (rootPort Q k)
    have hb := (gamma_mem_branch_iff C rfl hm).2 ⟨hs.le,hz.2.1.le⟩
    have hb' : C.Γ z ∈ branchSet Q 2 (rootPort Q k) := by
      simpa only [show originalPortSeam Q 2 (rootPort Q k) = theorem42RootSeam Q (rootPort Q k) from rfl,
        seamPort_theorem42RootSeam] using hb
    have hr : C.Γ z ∈ range (rootIn Q) := by
      obtain ⟨p,hp⟩ := hR
      exact ⟨(thinnedRoot G (certifiedCollars Q)).map p,hp⟩
    have hx : C.Γ z ∈ range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) := ⟨hr,hb'⟩
    rw [original_root_branch_overlap] at hx
    obtain ⟨v,hv⟩ := hx
    have hn : C.Γ z ∈ seamLocus Q 3 := by
      rw [← hv]
      change rootIn Q (rootAttach Q k v).val ∈ seamLocus Q 3
      rw [rootAttach_stage]
      exact mem_iUnion.mpr ⟨originalPortSeam Q 2 (rootPort Q k),v,rfl⟩
    exact hs.ne' (C.off_seams z hm hn).1
  refine ⟨hd,?_⟩
  intro hr
  exact lt_of_le_of_ne hd (fun he => hr.not_ge (old_root_depthZero_bound G a he hz.2.1.le hR))

/-- On the parent side the old chart reads the moved cylinder parameter
and the scaled cylinder time, with the old core case fixed exactly. -/
theorem root_collar_read {q : Ambient} {τ : ℝ}
    (hq : q ∈ seamModel (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta C'.ε) (hσ : q.1.im ≤ 0)
    (hu : C'.Γ q ∈ rootRoom h41 G pin a τ) :
    let w := oldCoordinates a τ (oldMap h41 G pin (C'.Γ q))
    w ∈ crossingSrc (oldHost a) τ ∧
      ((oldHost a).Γ w = oldMap h41 G pin (C'.Γ q)) ∧
      ((∃ p : RootPositive Q, ∃ t : unitInterval,
        let S := rootSpine G
        let b := ((cylinderMotion (Q := Q)).move (t,p)).2
        C'.Γ q = B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q)
          (S.cylinder (mappingCylinderProduct S.collapse (p,t))) ∧
        w = oldCoordinates a τ
          (rootIn Q (S.cylinder (mappingCylinderProduct S.collapse
            (b,scaledTime (cylinderScale (Q := Q)).scale (cylinderScale (Q := Q)).pos
              (cylinderScale (Q := Q)).le_one (b,t)))))) ∨
        ∃ c : PlacementContract.ActualCore (RootSign Q),
          C'.Γ q = B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2 (rootVertex Q) c.val ∧
          w = oldCoordinates a τ (rootIn Q c.val)) := by
  dsimp only
  obtain ⟨p,hp⟩ := root_rep h41 G pin a C' hq hσ
  have hchart := oldCoordinates_rep a τ hu
  refine ⟨hchart.1,hchart.2,?_⟩
  let S := rootSpine G
  obtain h | h := cylinder_cases S.collapse (S.cylinder.symm p)
  · obtain ⟨⟨b,t⟩,hb⟩ := h
    have hbp : S.cylinder (mappingCylinderProduct S.collapse (b,t)) = p := by
      rw [hb,Homeomorph.apply_symm_apply]
    left
    have hs := hp.trans (congrArg (B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2
      (rootVertex Q)) hbp.symm)
    exact ⟨b,t,hs,congrArg (oldCoordinates a τ)
      ((congrArg (oldMap h41 G pin) hs).trans (old_root_cylinder h41 G pin b t))⟩
  · obtain ⟨c,hc⟩ := h
    have hcp : p = c.val := by
      rw [← S.core_eq c,hc,Homeomorph.apply_symm_apply]
    have hp' := hp.trans (congrArg (B7GraftSource.rootBlock Q (ChildTree h41 G pin) 2
      (rootVertex Q)) hcp)
    right
    refine ⟨c,hp',?_⟩
    rw [hp',(actualPlacement h41 G pin).readRoot]
    exact congrArg (oldCoordinates a τ)
      ((thinnedRoot G (certifiedCollars Q)).into_core (half Q) (half_pos Q) (half_lt_one Q) c)

end Poincare4D.B7OffSeam
