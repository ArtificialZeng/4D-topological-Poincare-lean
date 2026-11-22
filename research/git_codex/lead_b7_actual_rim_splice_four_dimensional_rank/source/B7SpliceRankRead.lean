import B7SpliceRankModel

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7SpliceRank

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (modelChart_val)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingPatch crossingSrc crossing_source)
open B7SectorSplice (Scale Fits domain tube formula lift targetRadius)
open B7FullRim (eq_shift_of_collar)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable {P : Scale} {r η : ℝ}

def patch (C' : SeamCollar B' s') (η τ θ : ℝ) : Set (Stage S n) :=
  domain C' η ∩ (rimChart C' τ θ).source

def rawNormal (C' : SeamCollar B' s') (τ θ : ℝ) (x : Stage S n) : ℂ :=
  SSLeafPow.pow32 (B7RimGerm.normal (rimChart C' τ θ x).val)

theorem patch_open (C' : SeamCollar B' s') (η τ θ : ℝ) : IsOpen (patch C' η τ θ) :=
  (B7SectorSplice.domain_open C' η).inter (rimChart C' τ θ).open_source

theorem patch_rep (C' : SeamCollar B' s') (τ θ : ℝ) {x : Stage S n}
    (hx : x ∈ patch C' η τ θ) : ∃ q, q ∈ tube C' η ∧ q ∈ rimSrc C' τ θ ∧ C'.Γ q = x := by
  obtain ⟨p,hp,hx'⟩ := hx.1
  have he := hx.2
  rw [rimChart_source] at he
  obtain ⟨q,hq,hq'⟩ := he
  obtain ⟨j,rfl⟩ := eq_shift_of_collar C' hp.1 hq.1.1 (hx'.trans hq'.symm)
  exact ⟨_, B7SectorSplice.tube_shift C' j hp,hq,hq'⟩

theorem patch_covers (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) {x : Stage S n} (hx : x ∈ domain C' η) :
    ∃ τ θ, x ∈ patch C' η τ θ := by
  obtain ⟨q,hq,rfl⟩ := hx
  have hρ : s'.delta - C'.ε < ‖q.2‖ := by
    have h := Complex.abs_re_le_norm (B7RimGerm.radialDepth s'.delta q)
    rw [B7SectorSplice.rad_re, ← B7SectorSplice.forwardNormal_norm] at h
    linarith [(abs_lt.mp (h.trans_lt hq.2)).1,F.source_lt]
  have hn := norm_pos_iff.mp (B7SectorSplice.tube_source_pos C' C F hq)
  have hr : q ∈ rimSrc C' q.1.re q.2.arg :=
    ⟨⟨hq.1,B7SectorSplice.mem_own_phase q⟩,hρ,SSLeafFields.rotate_mem_slitPlane hn⟩
  refine ⟨q.1.re,q.2.arg,⟨q,hq,rfl⟩,?_⟩
  rw [rimChart_source]
  exact ⟨q,hr,rfl⟩

theorem rounded_mem_half (w : H4) : B7RimGerm.normal w.val ∈ SSLeafPow.halfPlane := by
  simpa [B7RimGerm.normal,SSLeafPow.halfPlane] using w.property

theorem continuousOn_rawNormal (C' : SeamCollar B' s') (τ θ : ℝ) :
    ContinuousOn (rawNormal C' τ θ) (rimChart C' τ θ).source := by
  have h : Continuous (fun w : H4 => SSLeafPow.pow32 (B7RimGerm.normal w.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    apply (SSLeafPow.continuousAt_pow32 (rounded_mem_half w)).comp (f := fun z : H4 => B7RimGerm.normal z.val)
    unfold B7RimGerm.normal
    fun_prop
  exact h.comp_continuousOn (rimChart C' τ θ).continuousOn

theorem rawNormal_rep (C' : SeamCollar B' s') (τ θ : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C' τ θ) :
    rawNormal C' τ θ (C'.Γ q) = forwardNormal s'.delta q := by
  rw [rawNormal, B7RimGerm.roundedNormal_read C' τ θ hq,
    SSLeafPow.pow32_pow23 (forwardNormal_mem_sector C' hq.1.1)]

private theorem polar_rescale (R θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    polar R (argNear θ z) = (R / ‖z‖) • z := by
  have h := congrArg (fun w : ℂ => (R / ‖z‖) • w) (polar_reconstruct θ z)
  apply Eq.trans ?_ h
  rw [Complex.real_smul]
  unfold polar
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (norm_pos_iff.mpr hz).ne']

theorem polarLift_rep (C' : SeamCollar B' s') (τ θ : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C' τ θ) :
    polarLift P r (rimChart C' τ θ (C'.Γ q)).val = lift P s'.delta r q := by
  have hn : wNormal P (rimChart C' τ θ (C'.Γ q)).val =
      B7SectorSplice.normal P (forwardNormal s'.delta q) :=
    congrArg (B7SectorSplice.normal P) (rawNormal_rep C' τ θ hq)
  unfold polarLift
  rw [hn,rimChart_apply_val C' τ θ hq]
  exact Prod.ext rfl (polar_rescale _ θ (rimSrc_normal_ne_zero C' hq))

theorem polarLift_radius_pos (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {x : Stage S n} (hx : x ∈ patch C' η τ θ) :
    0 < r + (wNormal P (rimChart C' τ θ x).val).re := by
  obtain ⟨q,hq,hw,rfl⟩ := patch_rep C' τ θ hx
  change 0 < r + (B7SectorSplice.normal P (rawNormal C' τ θ (C'.Γ q))).re
  rw [rawNormal_rep C' τ θ hw]
  exact (B7SectorSplice.fits_output C' C F hq).1

theorem patch_angle (C' : SeamCollar B' s') (τ θ : ℝ) {x : Stage S n}
    (hx : x ∈ patch C' η τ θ) : |(rimChart C' τ θ x).val 3 - θ| < Real.pi := by
  have ht : rimChart C' τ θ x ∈ rimTarget C' τ θ := by
    rw [← rimChart_target]
    exact (rimChart C' τ θ).map_source hx.2
  exact ht.2.2.2

theorem polarLift_crossing (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {x : Stage S n} (hx : x ∈ patch C' η τ θ) :
    polarLift P r (rimChart C' τ θ x).val ∈ crossingSrc C τ := by
  obtain ⟨q,hq,hw,rfl⟩ := patch_rep C' τ θ hx
  rw [polarLift_rep C' τ θ hw]
  obtain ⟨_,hσ,hρ⟩ := B7SectorSplice.fits_output C' C F hq
  refine ⟨hσ,hρ,?_⟩
  rw [B7SectorSplice.lift_phase]
  exact hw.1.2

theorem formula_read (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {x : Stage S n} (hx : x ∈ patch C' η τ θ) :
    formula C' C P r η x = C.Γ (polarLift P r (rimChart C' τ θ x).val) := by
  obtain ⟨q,hq,hw,rfl⟩ := patch_rep C' τ θ hx
  rw [polarLift_rep C' τ θ hw,B7SectorSplice.formula_rep C' C F hq]

/-- Literal read in the old strict-crossing chart, including output membership. -/
theorem host_read (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {x : Stage S n} (hx : x ∈ patch C' η τ θ) :
    formula C' C P r η x ∈ (crossingPatch C τ).half.source ∧
      ((crossingPatch C τ).half (formula C' C P r η x)).val =
        hostOut P r (rimChart C' τ θ x).val := by
  have h := polarLift_crossing C' C F τ θ hx
  rw [formula_read C' C F τ θ hx]
  constructor
  · rw [crossing_source]
    exact ⟨_,h,rfl⟩
  · let q : crossingSrc C τ := ⟨_,h⟩
    change ((crossingPatch C τ).half ((crossingPatch C τ).map q)).val = _
    rw [AmbientPatch.half_apply,modelChart_val]
    rfl

def inner (C' : SeamCollar B' s') (P : Scale) (η τ θ : ℝ) : Set (Stage S n) :=
  patch C' η τ θ ∩ {x | ‖rawNormal C' τ θ x‖ < P.a}

def outer (C' : SeamCollar B' s') (η τ θ : ℝ) : Set (Stage S n) :=
  patch C' η τ θ ∩ {x | rawNormal C' τ θ x ≠ 0}

theorem inner_open (C' : SeamCollar B' s') (P : Scale) (η τ θ : ℝ) :
    IsOpen (inner C' P η τ θ) :=
  (((continuousOn_rawNormal C' τ θ).mono inter_subset_right).norm).isOpen_inter_preimage
    (patch_open C' η τ θ) (isOpen_gt' P.a)

theorem outer_open (C' : SeamCollar B' s') (η τ θ : ℝ) : IsOpen (outer C' η τ θ) :=
  ((continuousOn_rawNormal C' τ θ).mono inter_subset_right).isOpen_inter_preimage
    (patch_open C' η τ θ) isOpen_compl_singleton

theorem inner_read (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {x : Stage S n} (hx : x ∈ inner C' P η τ θ) :
    x ∈ B7RimGerm.sourceDomain C' C τ θ r P.c ∧
      formula C' C P r η x = B7RimGerm.localFormula C' C τ θ r P.c x := by
  let w := (rimChart C' τ θ x).val
  have hh := rounded_mem_half (rimChart C' τ θ x)
  have hu : wNormal P w = B7RimGerm.Y P.c (B7RimGerm.normal w) := by
    unfold wNormal
    rw [B7SectorSplice.normal_near P (SSLeafPow.pow32_mem hh) hx.2.le,
      SSLeafPow.pow23_pow32 hh]
  have he : polarLift P r w = B7RimGerm.forward r P.c w := by
    unfold polarLift B7RimGerm.forward B7RimGerm.targetRadius
    rw [hu]
  have hp := polarLift_radius_pos C' C F τ θ hx.1
  change 0 < r + (wNormal P w).re at hp
  rw [hu] at hp
  have hc := polarLift_crossing C' C F τ θ hx.1
  rw [he] at hc
  refine ⟨⟨hx.1.2,⟨hp, patch_angle C' τ θ hx.1⟩,hc⟩,?_⟩
  rw [formula_read C' C F τ θ hx.1,he]
  rfl

end Poincare4D.B7SpliceRank
