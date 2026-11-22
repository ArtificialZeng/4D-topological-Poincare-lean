import B7RimActual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Function
open scoped Manifold ContDiff
namespace Poincare4D.B7RimGerm

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary SmoothStage)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingSrc crossingPatch isOpen_crossingSrc)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

/-- The coordinates of the actual local image are exactly one closed side of
a regular zero set in an open strict-crossing target neighborhood. -/
theorem targetModel_image_and_boundary (C' : SeamCollar B' s') (C : SeamCollar B s)
    (τ θ r c : ℝ) (hc : c ≠ 0) :
    ∃ V : Set Ambient, IsOpen V ∧ V ⊆ crossingSrc C τ ∧
      range (targetModel C' C τ θ r c) = {q ∈ V | 0 ≤ defining r c q} ∧
      targetModel C' C τ θ r c '' {x | (x : Stage S n) ∈ physicalBoundary S n} =
        {q ∈ V | defining r c q = 0} ∧
      ∀ q ∈ V, fderiv ℝ (defining r c) q ≠ 0 := by
  let e := rimChart C' τ θ
  obtain ⟨W,hW,hrim⟩ : ∃ W : Set E4, IsOpen W ∧
      (fun y : H4 => y.val) ⁻¹' W = e.target := isOpen_induced_iff.mp e.open_target
  let V := (polarTarget θ ∩ inverse r c θ ⁻¹' W) ∩ crossingSrc C τ
  have hcont : ContinuousOn (inverse r c θ) (polarTarget θ) :=
    fun _ hq => (inverse_contDiffAt r c θ hq).continuousAt.continuousWithinAt
  have hRange : range (targetModel C' C τ θ r c) = {q ∈ V | 0 ≤ defining r c q} := by
    ext q
    constructor
    · rintro ⟨x,rfl⟩
      let w := (e x).val
      have hw : w ∈ polarSource r c θ := x.property.2.1
      have he : e x ∈ e.target := e.map_source x.property.1
      have hW' : w ∈ W := by
        change e x ∈ (fun y : H4 => y.val) ⁻¹' W
        rwa [hrim]
      change forward r c w ∈ {q ∈ V | 0 ≤ defining r c q}
      refine ⟨⟨⟨forward_mem_polarTarget hw,?_⟩,x.property.2.2⟩,?_⟩
      · change inverse r c θ (forward r c w) ∈ W
        rw [inverse_forward hc hw]
        exact hW'
      · rw [defining_forward hc hw.1.le]
        exact (e x).property
    · rintro ⟨hq,hdef⟩
      let y : H4 := ⟨inverse r c θ q,hdef⟩
      have hy : y ∈ e.target := by
        rw [← hrim]
        exact hq.1.2
      have he : e (e.symm y) = y := e.right_inv hy
      have hx : e.symm y ∈ sourceDomain C' C τ θ r c := by
        refine ⟨e.symm.map_source hy,?_⟩
        change (e (e.symm y)).val ∈ fullWindow C τ θ r c
        rw [he]
        exact ⟨inverse_mem_polarSource hc hq.1.1,by
          change forward r c (inverse r c θ q) ∈ crossingSrc C τ
          rw [forward_inverse hc]
          exact hq.2⟩
      refine ⟨⟨e.symm y,hx⟩,?_⟩
      change forward r c (e (e.symm y)).val = q
      rw [he]
      exact forward_inverse hc θ q
  refine ⟨V,(hcont.isOpen_inter_preimage (polarTarget_open θ) hW).inter (isOpen_crossingSrc C τ),
    inter_subset_right, hRange, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(show targetModel C' C τ θ r c x ∈ {q ∈ V | 0 ≤ defining r c q} by
        rw [← hRange]; exact mem_range_self x).1,
        (localMap_boundary_equation C' C τ θ r c hc x).mp hx⟩
    · rintro ⟨hq,hdef⟩
      have hmem : q ∈ range (targetModel C' C τ θ r c) := by
        rw [hRange]
        exact ⟨hq,hdef.ge⟩
      obtain ⟨x,rfl⟩ := hmem
      exact ⟨x,(localMap_boundary_equation C' C τ θ r c hc x).mpr hdef,rfl⟩
  · intro q hq
    have hw := inverse_mem_polarSource (r := r) (c := c) hc hq.1.1
    have hr := defining_regular hc hw
    rwa [forward_inverse hc] at hr

/-- Ambient formula for the germ, whose restriction is the actual local embedding. -/
def localFormula (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ) (x : Stage S n) : Stage Q m :=
  C.Γ (forward r c (rimChart C' τ θ x).val)

/-- Smoothness in installed atlases follows when they actually contain the
rounded source chart and the old strict-crossing chart. -/
theorem localFormula_contMDiffOn (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : rimChart C' τ θ ∈ A'.charts.atlas) (hHost : (crossingPatch C τ).half ∈ A.charts.atlas) :
    letI := A'.charts
    letI := A.charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (localFormula C' C τ θ r c) (sourceDomain C' C τ θ r c) := by
  let := A'.charts
  let := A.charts
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage S n) := A'.manifold
  let _ : IsManifold (𝓡∂ 4) ∞ (Stage Q m) := A.manifold
  let e := rimChart C' τ θ
  let f := (crossingPatch C τ).half
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Stage S n) := IsManifold.subset_maximalAtlas hSource
  have hf : f ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Stage Q m) := IsManifold.subset_maximalAtlas hHost
  have hs : sourceDomain C' C τ θ r c ⊆ e.source := inter_subset_left
  have ht : MapsTo (localFormula C' C τ θ r c) (sourceDomain C' C τ θ r c) f.source :=
    fun x hx => (localMap_host_chart C' C τ θ r c ⟨x,hx⟩).1
  apply (contMDiffOn_iff_of_mem_maximalAtlas' he hf hs ht).mpr
  apply (hostCoordinates_contDiff r c).contDiffOn.congr
  rintro _ ⟨x,hx,rfl⟩
  have hleft : (e.extend (𝓡∂ 4)).symm (e.extend (𝓡∂ 4) x) = x :=
    (e.extend (𝓡∂ 4)).left_inv (by simpa using hx.1)
  change (f (localFormula C' C τ θ r c ((e.extend (𝓡∂ 4)).symm (e.extend (𝓡∂ 4) x)))).val =
    hostCoordinates r c (e x).val
  rw [hleft]
  exact (localMap_host_chart C' C τ θ r c ⟨x,hx⟩).2

/-- The full-extension derivative is also the derivative within the real half model. -/
theorem localMap_coordinate_fderivWithin_injective (C' : SeamCollar B' s') (C : SeamCollar B s)
    (τ θ r c : ℝ) (hc : c ≠ 0) (x : sourceDomain C' C τ θ r c) :
    Injective (fderivWithin ℝ (hostCoordinates r c) (range (𝓡∂ 4)) (rimChart C' τ θ x).val) := by
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 4)) (rimChart C' τ θ x).val :=
    (𝓡∂ 4).uniqueDiffOn _ (mem_range_self (rimChart C' τ θ x))
  rw [DifferentiableAt.fderivWithin ((hostCoordinates_contDiff r c).contDiffAt.differentiableAt (by simp)) hu]
  exact hostCoordinates_fderiv_injective hc x.property.2.1

end Poincare4D.B7RimGerm
