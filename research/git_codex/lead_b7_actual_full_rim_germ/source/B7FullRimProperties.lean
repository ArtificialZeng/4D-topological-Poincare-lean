import B7FullRimEmbedding
import B7RimManifoldDerivative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Function
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.B7FullRim

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage physicalBoundary rootMark SmoothStage)
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead SSRimCharts B7RimGerm
open SSLeafCrossing (crossingPatch)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

theorem fullMap_center (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (hr : 0 < r) (hrs : r < s.delta) (hc : c ≠ 0) :
    fullMap C' C r c hc ⟨C'.Γ (rimPoint s'.delta τ θ),
      fullDomain_contains_rim C' C r c hr hrs τ θ⟩ = C.Γ (rimPoint r τ θ) := by
  have h := rimPoint_mem_domain C' C τ θ r c hr hrs
  rw [fullMap_window C' C τ θ r c hc ⟨_,h⟩]
  change C.Γ (forward r c (rimChart C' τ θ (C'.Γ (rimPoint s'.delta τ θ))).val) = _
  rw [rimPoint_chart,forward_rimCoordinates]

theorem fullDomain_contains_whole_rim (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hr : 0 < r) (hrs : r < s.delta) {q : Ambient} (hσ : q.1.im = 0) (hρ : ‖q.2‖ = s'.delta) :
    C'.Γ q ∈ fullDomain C' C r c := by
  have hn : q = rimPoint s'.delta q.1.re (argNear 0 q.2) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [B7RimGerm.rimPoint,hσ]
    · change q.2 = polar s'.delta (argNear 0 q.2)
      rw [← hρ,polar_reconstruct]
  rw [hn]
  exact fullDomain_contains_rim C' C r c hr hrs _ _

theorem fullSource_boundary_read (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) {q : Ambient} (hq : q ∈ admissible C' C r c) :
    C'.Γ q ∈ physicalBoundary S n ↔ defining r c (out s'.delta r c q) = 0 := by
  let τ := q.1.re
  let θ := q.2.arg
  have hphase : q ∈ phaseWindow τ := by simp [τ,phaseWindow]
  have hslit : q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane :=
    SSLeafFields.rotate_mem_slitPlane (norm_pos_iff.mp (admissible_norm_pos C' C r c hq))
  have hsrc : q ∈ rimSrc C' τ θ := ⟨⟨hq.1,hphase⟩,hq.2.1,hslit⟩
  have hw := window_of_admissible C' C τ θ r c hq hphase hslit
  have he := localMap_boundary_equation C' C τ θ r c hc ⟨C'.Γ q,hw⟩
  change C'.Γ q ∈ physicalBoundary S n ↔
    defining r c (forward r c (rimChart C' τ θ (C'.Γ q)).val) = 0 at he
  rwa [forward_eq_out C' τ θ r c hsrc] at he

theorem out_seam (δ r c : ℝ) {q : Ambient} (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ δ) :
    out δ r c q = ((q.1.re : ℂ),
      ((r - c * (δ - ‖q.2‖) ^ (2/3 : ℝ)) / ‖q.2‖) • q.2) := by
  unfold out radius roundedNormal
  rw [seam_targetNormal δ c hσ hρ]
  simp [sub_eq_add_neg]

theorem out_child_side (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : 0 < c) {q : Ambient} (hq : q ∈ admissible C' C r c) (hσ : 0 < q.1.im) :
    0 < (out s'.delta r c q).1.im := by
  rw [out_depth]
  exact child_target_depth C' hq.1 hc hσ

theorem out_parent_side (C' : SeamCollar B' s') (r c : ℝ)
    (hc : 0 < c) {q : Ambient} (hq : q ∈ parentPiece s'.delta C'.ε) :
    (out s'.delta r c q).1.im < 0 := by
  rw [out_depth]
  exact parent_target_depth C' hq hc

/-- The common map reads the original source and host marks pointwise, with the full phase
coordinate and the two exact normal-coordinate normalizations. -/
theorem fullMap_original_marks (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) (x : fullDomain C' C r c)
    {q : Ambient} (hq : q ∈ admissible C' C r c) (hx : C'.Γ q = x.val)
    (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ s'.delta) :
    ∃ (a : FiniteKinkPorts.OuterTorus s'.count) (b : FiniteKinkPorts.OuterTorus s.count),
      a.1 = (FiniteOuterCoordinates.circleCoordinate s'.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      b.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s'.delta) • q.2 ∧
      (b.2 : ℂ) = (normalRadius / s.delta) •
        (((r - c * (s'.delta - ‖q.2‖) ^ (2/3 : ℝ)) / ‖q.2‖) • q.2) ∧
      x.val = s'.childMark a ∧ x.val = s'.parentMark a ∧
      fullMap C' C r c hc x = s.childMark b ∧ fullMap C' C r c hc x = s.parentMark b := by
  let p := out s'.delta r c q
  have hσp : p.1.im = 0 := by rw [show p = _ from out_seam s'.delta r c hσ hρ]; rfl
  have hp := out_in_model C' C r c hq
  obtain ⟨a,haPhase,haNormal,ha⟩ := C'.seam q hq.1 hσ hρ
  obtain ⟨b,hbPhase,hbNormal,hb⟩ := C.seam p hp hσp hq.2.2.2.2.le
  have ha' : x.val = s'.childMark a := hx.symm.trans ha
  have hb' : fullMap C' C r c hc x = s.childMark b :=
    (fullMap_rep C' C r c hc x hq hx).trans hb
  refine ⟨a,b,haPhase,?_,haNormal,?_,ha',ha'.trans (SSLeafCarrier.childMark_eq_parentMark S n s' a),
    hb',hb'.trans (SSLeafCarrier.childMark_eq_parentMark Q m s b)⟩
  · simpa only [p,out_phase] using hbPhase
  · rw [hbNormal]
    unfold p
    rw [out_seam s'.delta r c hσ hρ]

theorem fullFormula_contMDiffOn (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : ∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas)
    (hHost : ∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas) :
    letI := A'.charts
    letI := A.charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (fullFormula C' C r c) (fullDomain C' C r c) := by
  let := A'.charts
  let := A.charts
  intro x hx
  obtain ⟨⟨τ,θ⟩,hw⟩ := mem_iUnion.mp hx
  have hU := (sourceDomain_open C' C τ θ r c).mem_nhds hw
  have hlocal := (localFormula_contMDiffOn C' C τ θ r c A' A (hSource τ θ) (hHost τ)).contMDiffAt hU
  have he : fullFormula C' C r c =ᶠ[𝓝 x] localFormula C' C τ θ r c := by
    filter_upwards [hU] with y hy
    exact fullFormula_window C' C τ θ r c hy
  exact (hlocal.congr_of_eventuallyEq he).contMDiffWithinAt

theorem fullFormula_mfderiv_injective (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) (A' : SmoothStage S n) (A : SmoothStage Q m)
    (hSource : ∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas)
    (hHost : ∀ τ, (crossingPatch C τ).half ∈ A.charts.atlas)
    (x : fullDomain C' C r c) :
    letI := A'.charts
    letI := A.charts
    Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (fullFormula C' C r c) x.val) := by
  let := A'.charts
  let := A.charts
  obtain ⟨⟨τ,θ⟩,hw⟩ := mem_iUnion.mp x.property
  have he : fullFormula C' C r c =ᶠ[𝓝 x.val] localFormula C' C τ θ r c := by
    filter_upwards [(sourceDomain_open C' C τ θ r c).mem_nhds hw] with y hy
    exact fullFormula_window C' C τ θ r c hy
  rw [he.mfderiv_eq]
  exact localFormula_mfderiv_injective C' C τ θ r c hc A' A (hSource τ θ) (hHost τ) ⟨x.val,hw⟩

theorem fullMap_avoids_normalZero (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) (x : fullDomain C' C r c) :
    x.val ∉ normalZeroSection C' ∧ fullMap C' C r c hc x ∉ normalZeroSection C := by
  obtain ⟨⟨τ,θ⟩,hw⟩ := mem_iUnion.mp x.property
  rw [fullMap_window C' C τ θ r c hc ⟨x.val,hw⟩ x.property]
  exact ⟨source_avoids_normalZero C' C τ θ r c ⟨x.val,hw⟩,
    target_avoids_normalZero C' C τ θ r c ⟨x.val,hw⟩⟩

/-- One open domain around the whole rim with both negative marks excluded. -/
def relativeDomain (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) : Set (Stage S n) :=
  (fullDomain C' C r c ∩ fullFormula C' C r c ⁻¹' (range (rootMark Q m))ᶜ) ∩
    (range (rootMark S n))ᶜ

theorem relativeDomain_open (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) : IsOpen (relativeDomain C' C r c) :=
  ((fullFormula_continuousOn C' C r c hc).isOpen_inter_preimage (fullDomain_open C' C r c)
    (isCompact_range (rootMark Q m).continuous).isClosed.isOpen_compl).inter
      (isCompact_range (rootMark S n).continuous).isClosed.isOpen_compl

theorem relativeDomain_contains_rim (C' : SeamCollar B' s') (C : SeamCollar B s)
    (hs' : s'.d = 0) (hs : s.d = 0) (τ θ r c : ℝ)
    (hr : 0 < r) (hrs : r < s.delta) (hc : c ≠ 0) :
    C'.Γ (rimPoint s'.delta τ θ) ∈ relativeDomain C' C r c := by
  obtain ⟨V,_,hx,hsub,hprotect⟩ := exists_relative_support C' C hs' hs τ θ r c hr hrs hc
  have hwindow := hsub hx
  refine ⟨⟨window_subset C' C τ θ r c hwindow,?_⟩,(hprotect _ hx).1⟩
  change fullFormula C' C r c (C'.Γ (rimPoint s'.delta τ θ)) ∉ range (rootMark Q m)
  rw [fullFormula_window C' C τ θ r c hwindow]
  exact (hprotect _ hx).2.2.1

theorem relativeDomain_avoids_marks (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) (x : relativeDomain C' C r c) :
    x.val ∉ range (rootMark S n) ∧ x.val ∉ normalZeroSection C' ∧
      fullFormula C' C r c x.val ∉ range (rootMark Q m) ∧
      fullFormula C' C r c x.val ∉ normalZeroSection C := by
  have h := fullMap_avoids_normalZero C' C r c hc ⟨x.val,x.property.1.1⟩
  exact ⟨x.property.2,h.1,x.property.1.2,h.2⟩

/-- The frozen exact target with common radius delta/2 and common scale one. -/
theorem actualPortTarget_holds : actualPortTarget := by
  intro Q T m n a B' B C' C
  let r := (originalPortSeam Q m a).delta / 2
  have hδ : 0 < (originalPortSeam Q m a).delta := lt_trans C.ε_pos C.ε_lt
  have hr : 0 < r := by dsimp [r]; linarith
  have hrs : r < (originalPortSeam Q m a).delta := by dsimp [r]; linarith
  have hc : (1 : ℝ) ≠ 0 := one_ne_zero
  exact ⟨fullDomain_open C' C r 1,fullDomain_contains_rim C' C r 1 hr hrs,
    fullMap C' C r 1 hc,fullMap_embedding C' C r 1 hc,
    fun τ θ x hx => fullMap_window C' C τ θ r 1 hc x hx,fullMap_avoids_boundary C' C r 1 hc⟩

end Poincare4D.B7FullRim
