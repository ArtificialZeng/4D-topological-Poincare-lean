import B7RimNormalForm
import SSRimRounding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7RimGerm

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (modelChart_val)
open SmoothStageLead
open SSRimCharts
open SSLeafCrossing (crossingSrc crossingSrc_model isOpen_crossingSrc crossingPatch crossing_source)

def rimPoint (δ τ θ : ℝ) : Ambient := ((τ : ℂ), polar δ θ)
def rimCoordinates (τ θ : ℝ) : E4 := !₂[0,τ,0,θ]

private theorem rimCoordinates_normal (τ θ : ℝ) : normal (rimCoordinates τ θ) = 0 := by
  simp [normal, rimCoordinates]

theorem forward_rimCoordinates (r c τ θ : ℝ) :
    forward r c (rimCoordinates τ θ) = rimPoint r τ θ := by
  unfold forward targetRadius
  rw [rimCoordinates_normal]
  simp [Y, rimCoordinates, rimPoint]

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

/-- The actual rounded chart contains the selected rim point at its original phase and angle. -/
theorem rimPoint_mem (C' : SeamCollar B' s') (τ θ : ℝ) :
    rimPoint s'.delta τ θ ∈ rimSrc C' τ θ := by
  have hδ : 0 < s'.delta := lt_trans C'.ε_pos C'.ε_lt
  have hn : ‖(rimPoint s'.delta τ θ).2‖ = s'.delta := norm_polar hδ.le θ
  refine ⟨⟨⟨?_,?_,Or.inr hn.le⟩,?_⟩,?_,?_⟩
  · simpa [rimPoint] using C'.ε_pos
  · rw [hn]; linarith [C'.ε_pos]
  · simp [rimPoint, phaseWindow]
  · rw [hn]; linarith [C'.ε_pos]
  · change polar s'.delta θ * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane
    rw [polar_rotate, sub_self]
    exact polar_mem_slitPlane hδ (by simp [Real.pi_pos])

theorem rimPoint_chart (C' : SeamCollar B' s') (τ θ : ℝ) :
    (rimChart C' τ θ (C'.Γ (rimPoint s'.delta τ θ))).val = rimCoordinates τ θ := by
  rw [rimChart_apply_val C' τ θ (rimPoint_mem C' τ θ)]
  have hδ : 0 < s'.delta := lt_trans C'.ε_pos C'.ε_lt
  have hzero : forwardNormal s'.delta (rimPoint s'.delta τ θ) = 0 := by
    simp [forwardNormal, rimPoint, rotateNormal, norm_polar hδ.le]
  have ha : argNear θ (rimPoint s'.delta τ θ).2 = θ := polar_argNear hδ (by simp [Real.pi_pos])
  rw [hzero, ha]
  norm_num [SSLeafPow.pow23, rimPoint, rimCoordinates]

def fullWindow (C : SeamCollar B s) (τ θ r c : ℝ) : Set E4 :=
  polarSource r c θ ∩ forward r c ⁻¹' crossingSrc C τ

theorem fullWindow_open (C : SeamCollar B s) (τ θ r c : ℝ) :
    IsOpen (fullWindow C τ θ r c) :=
  (polarSource_open r c θ).inter ((isOpen_crossingSrc C τ).preimage (forward_contDiff r c).continuous)

theorem rimCoordinates_mem_window (C : SeamCollar B s) (τ θ r c : ℝ)
    (hr : 0 < r) (hrs : r < s.delta) :
    rimCoordinates τ θ ∈ fullWindow C τ θ r c := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa [targetRadius, rimCoordinates_normal, Y] using hr
  · simp [rimCoordinates, Real.pi_pos]
  · change forward r c (rimCoordinates τ θ) ∈ crossingSrc C τ
    rw [forward_rimCoordinates]
    exact ⟨by simpa [rimPoint] using C.ε_pos,
      by simpa [rimPoint, norm_polar hr.le] using hrs, by simp [rimPoint]⟩

/-- An open neighborhood in the actual source stage, defined through the pinned rim chart. -/
def sourceDomain (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ) : Set (Stage S n) :=
  (rimChart C' τ θ).source ∩ (fun x => (rimChart C' τ θ x).val) ⁻¹' fullWindow C τ θ r c

theorem sourceDomain_open (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ) :
    IsOpen (sourceDomain C' C τ θ r c) :=
  (continuous_subtype_val.comp_continuousOn (rimChart C' τ θ).continuousOn).isOpen_inter_preimage
    (rimChart C' τ θ).open_source (fullWindow_open C τ θ r c)

theorem rimPoint_mem_domain (C' : SeamCollar B' s') (C : SeamCollar B s)
    (τ θ r c : ℝ) (hr : 0 < r) (hrs : r < s.delta) :
    C'.Γ (rimPoint s'.delta τ θ) ∈ sourceDomain C' C τ θ r c := by
  constructor
  · rw [rimChart_source]
    exact ⟨_, rimPoint_mem C' τ θ, rfl⟩
  · change (rimChart C' τ θ (C'.Γ (rimPoint s'.delta τ θ))).val ∈ fullWindow C τ θ r c
    rw [rimPoint_chart]
    exact rimCoordinates_mem_window C τ θ r c hr hrs

def targetModel (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) : Ambient :=
  forward r c (rimChart C' τ θ x).val

theorem targetModel_mem (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) :
    targetModel C' C τ θ r c x ∈ crossingSrc C τ := x.property.2.2

/-- The actual Stage-valued map, defined from the old host collar on the entire source neighborhood. -/
def localMap (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) : Stage Q m :=
  C.Γ (targetModel C' C τ θ r c x)

theorem localMap_in_strict_crossing (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) :
    localMap C' C τ θ r c x ∉ physicalBoundary Q m := by
  let q := targetModel C' C τ θ r c x
  have h := targetModel_mem C' C τ θ r c x
  rw [localMap, C.boundary q (crossingSrc_model C τ h).1]
  rintro (hbd | hbd)
  · exact (not_le_of_gt h.2.1) hbd.2
  · exact (ne_of_lt h.2.1) hbd.2

theorem localMap_host_chart (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) :
    localMap C' C τ θ r c x ∈ (crossingPatch C τ).half.source ∧
      ((crossingPatch C τ).half (localMap C' C τ θ r c x)).val =
        hostCoordinates r c (rimChart C' τ θ x).val := by
  constructor
  · rw [crossing_source]
    exact ⟨_, targetModel_mem C' C τ θ r c x, rfl⟩
  · change ((crossingPatch C τ).half
        ((crossingPatch C τ).map ⟨targetModel C' C τ θ r c x, x.property.2.2⟩)).val = _
    rw [AmbientPatch.half_apply, modelChart_val]
    rfl

theorem localMap_boundary_equation (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (hc : c ≠ 0) (x : sourceDomain C' C τ θ r c) :
    (x : Stage S n) ∈ physicalBoundary S n ↔ defining r c (targetModel C' C τ θ r c x) = 0 := by
  rw [targetModel, defining_forward hc x.property.2.1.1.le]
  have hx := x.property.1
  rw [rimChart_source] at hx
  obtain ⟨q,hq,hx⟩ := hx
  rw [← hx, C'.boundary q hq.1.1, SSRimRounding.rim_height C' τ θ hq]

end Poincare4D.B7RimGerm
