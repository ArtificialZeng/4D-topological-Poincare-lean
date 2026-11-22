import B7FullRimCoordinates
import B7RimBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7FullRim

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage physicalBoundary)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts B7RimGerm

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

theorem same_target (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    {q p : Ambient} (hq : q ∈ admissible C' C r c) (hp : p ∈ admissible C' C r c)
    (h : C'.Γ q = C'.Γ p) :
    C.Γ (out s'.delta r c q) = C.Γ (out s'.delta r c p) := by
  obtain ⟨j,rfl⟩ := eq_shift_of_collar C' hq.1 hp.1 h
  rw [out_shift, collar_shift C (out_in_model C' C r c hq)]

/-- In the full model the branch-free formula recovers the source normal, signed
depth and real phase. The quotient-level statement also allows integral shifts. -/
theorem out_injOn (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) (hc : c ≠ 0) :
    InjOn (out s'.delta r c) (admissible C' C r c) := by
  intro q hq p hp h
  have hq0 := admissible_norm_pos C' C r c hq
  have hp0 := admissible_norm_pos C' C r c hp
  have hqr := hq.2.2.1
  have hpr := hp.2.2.1
  have hρ : radius s'.delta r c q = radius s'.delta r c p := by
    have he := congrArg (fun z : Ambient => ‖z.2‖) h
    rwa [out_norm hq0 hqr,out_norm hp0 hpr] at he
  have hi : (roundedNormal s'.delta c q).im = (roundedNormal s'.delta c p).im := by
    simpa only [out_depth] using congrArg (fun z : Ambient => z.1.im) h
  have hn : roundedNormal s'.delta c q = roundedNormal s'.delta c p :=
    Complex.ext (add_left_cancel hρ) hi
  have hpow : SSLeafPow.pow23 (forwardNormal s'.delta q) =
      SSLeafPow.pow23 (forwardNormal s'.delta p) := by
    simpa only [roundedNormal, invY_Y hc] using congrArg (invY c) hn
  have hrot := congrArg SSLeafPow.pow32 hpow
  rw [SSLeafPow.pow32_pow23 (forwardNormal_mem_sector C' hq.1),
    SSLeafPow.pow32_pow23 (forwardNormal_mem_sector C' hp.1)] at hrot
  have hraw : radialDepth s'.delta q = radialDepth s'.delta p := by
    have he : -(radialDepth s'.delta q) * (Circle.exp (-(Real.pi/4)) : ℂ) =
        -(radialDepth s'.delta p) * (Circle.exp (-(Real.pi/4)) : ℂ) := hrot
    exact neg_inj.mp (mul_right_cancel₀ (by simp) he)
  have hnorm : ‖q.2‖ = ‖p.2‖ := by
    simpa [radialDepth] using congrArg Complex.re hraw
  have hdepth : q.1.im = p.1.im := by
    simpa [radialDepth] using congrArg Complex.im hraw
  have hphase : q.1.re = p.1.re := by
    simpa only [out_phase] using congrArg (fun z : Ambient => z.1.re) h
  refine Prod.ext (Complex.ext hphase hdepth) ?_
  calc
    q.2 = (‖q.2‖ / radius s'.delta r c q) • (out s'.delta r c q).2 :=
      (out_recovers_normal hq0 hqr).symm
    _ = (‖p.2‖ / radius s'.delta r c p) • (out s'.delta r c p).2 := by rw [hnorm,hρ,h]
    _ = p.2 := out_recovers_normal hp0 hpr

theorem same_source_of_target (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) {q p : Ambient} (hq : q ∈ admissible C' C r c) (hp : p ∈ admissible C' C r c)
    (h : C.Γ (out s'.delta r c q) = C.Γ (out s'.delta r c p)) :
    C'.Γ q = C'.Γ p := by
  obtain ⟨j,hj⟩ := eq_shift_of_collar C (out_in_model C' C r c hq)
    (out_in_model C' C r c hp) h
  rw [← out_shift] at hj
  have he := out_injOn C' C r c hc hp (admissible_shift C' C r c j hq) hj
  rw [he,collar_shift C' hq.1]

theorem fullDomain_open (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) :
    IsOpen (fullDomain C' C r c) :=
  isOpen_iUnion (fun p : ℝ × ℝ => sourceDomain_open C' C p.1 p.2 r c)

theorem window_subset (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ) :
    sourceDomain C' C τ θ r c ⊆ fullDomain C' C r c :=
  subset_iUnion (fun p : ℝ × ℝ => sourceDomain C' C p.1 p.2 r c) (τ,θ)

theorem fullDomain_contains_rim (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hr : 0 < r) (hδ : r < s.delta) (τ θ : ℝ) :
    C'.Γ (rimPoint s'.delta τ θ) ∈ fullDomain C' C r c :=
  window_subset C' C τ θ r c (rimPoint_mem_domain C' C τ θ r c hr hδ)

theorem admissible_representative (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (x : fullDomain C' C r c) : ∃ q, q ∈ admissible C' C r c ∧ C'.Γ q = x.val := by
  have hsub : fullDomain C' C r c ⊆ C'.Γ '' admissible C' C r c :=
    le_of_eq (fullDomain_eq_image C' C r c)
  exact hsub x.property

private def mapValue (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (x : fullDomain C' C r c) : Stage Q m :=
  C.Γ (out s'.delta r c (admissible_representative C' C r c x).choose)

private theorem mapValue_rep (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (x : fullDomain C' C r c) {q : Ambient} (hq : q ∈ admissible C' C r c)
    (hx : C'.Γ q = x.val) : mapValue C' C r c x = C.Γ (out s'.delta r c q) :=
  same_target C' C r c (admissible_representative C' C r c x).choose_spec.1 hq
    ((admissible_representative C' C r c x).choose_spec.2.trans hx.symm)

private theorem mapValue_window (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    (x : sourceDomain C' C τ θ r c) (hx : x.val ∈ fullDomain C' C r c) :
    mapValue C' C r c ⟨x.val,hx⟩ = localMap C' C τ θ r c x := by
  obtain ⟨y,hy⟩ := x
  have hs := hy.1
  rw [rimChart_source] at hs
  obtain ⟨q,hq,rfl⟩ := hs
  rw [mapValue_rep C' C r c _ (admissible_of_window C' C τ θ r c hq hy) rfl]
  change C.Γ (out s'.delta r c q) = C.Γ (forward r c (rimChart C' τ θ (C'.Γ q)).val)
  rw [forward_eq_out C' τ θ r c hq]

/-- On literal open-window overlaps the two pasted chart formulas agree pointwise. -/
theorem window_overlap (C' : SeamCollar B' s') (C : SeamCollar B s) (r c τ θ υ φ : ℝ)
    {x : Stage S n} (hx : x ∈ sourceDomain C' C τ θ r c) (hy : x ∈ sourceDomain C' C υ φ r c) :
    localMap C' C τ θ r c ⟨x,hx⟩ = localMap C' C υ φ r c ⟨x,hy⟩ :=
  let hu := window_subset C' C τ θ r c hx
  (mapValue_window C' C τ θ r c ⟨x,hx⟩ hu).symm.trans (mapValue_window C' C υ φ r c ⟨x,hy⟩ hu)

/-- Total formula used for local smoothness statements. Its domain is the full open union. -/
def fullFormula (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) (x : Stage S n) : Stage Q m := by
  classical
  exact if hx : x ∈ fullDomain C' C r c then mapValue C' C r c ⟨x,hx⟩ else C.Γ 0

theorem fullFormula_window (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {x : Stage S n} (hx : x ∈ sourceDomain C' C τ θ r c) :
    fullFormula C' C r c x = localMap C' C τ θ r c ⟨x,hx⟩ := by
  rw [fullFormula, dite_eq_left (window_subset C' C τ θ r c hx)]
  exact mapValue_window C' C τ θ r c ⟨x,hx⟩ _

theorem fullFormula_continuousOn (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) : ContinuousOn (fullFormula C' C r c) (fullDomain C' C r c) := by
  apply ContinuousOn.iUnion_of_isOpen (hs := fun p : ℝ × ℝ => sourceDomain_open C' C p.1 p.2 r c)
  rintro ⟨τ,θ⟩
  have hcont : ContinuousOn (localFormula C' C τ θ r c) (sourceDomain C' C τ θ r c) :=
    continuousOn_iff_continuous_domRestrict.mpr (localMap_embedding C' C τ θ r c hc).continuous
  exact hcont.congr fun x hx => fullFormula_window C' C τ θ r c hx

/-- The continuous map pasted on one open neighborhood of the entire actual rim. -/
def fullMap (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) (hc : c ≠ 0) :
    C(fullDomain C' C r c, Stage Q m) :=
  ⟨fun x => fullFormula C' C r c x.val,
    continuousOn_iff_continuous_domRestrict.mp (fullFormula_continuousOn C' C r c hc)⟩

theorem fullMap_rep (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) (hc : c ≠ 0)
    (x : fullDomain C' C r c) {q : Ambient} (hq : q ∈ admissible C' C r c)
    (hx : C'.Γ q = x.val) : fullMap C' C r c hc x = C.Γ (out s'.delta r c q) := by
  change fullFormula C' C r c x.val = _
  rw [fullFormula, dite_eq_left x.property]
  exact mapValue_rep C' C r c x hq hx

theorem fullMap_window (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ) (hc : c ≠ 0)
    (x : sourceDomain C' C τ θ r c) (h : x.val ∈ fullDomain C' C r c) :
    fullMap C' C r c hc ⟨x.val,h⟩ = localMap C' C τ θ r c x :=
  fullFormula_window C' C τ θ r c x.property

theorem fullMap_injective (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ) (hc : c ≠ 0) :
    Function.Injective (fullMap C' C r c hc) := by
  intro x y h
  obtain ⟨q,hq,hx⟩ := admissible_representative C' C r c x
  obtain ⟨p,hp,hy⟩ := admissible_representative C' C r c y
  rw [fullMap_rep C' C r c hc x hq hx,fullMap_rep C' C r c hc y hp hy] at h
  exact Subtype.ext (hx.symm.trans ((same_source_of_target C' C r c hc hq hp h).trans hy))

theorem fullMap_avoids_boundary (C' : SeamCollar B' s') (C : SeamCollar B s) (r c : ℝ)
    (hc : c ≠ 0) (x : fullDomain C' C r c) : fullMap C' C r c hc x ∉ physicalBoundary Q m := by
  obtain ⟨⟨τ,θ⟩,hx⟩ := mem_iUnion.mp x.property
  rw [fullMap_window C' C τ θ r c hc ⟨x.val,hx⟩ x.property]
  exact localMap_in_strict_crossing C' C τ θ r c ⟨x.val,hx⟩

end Poincare4D.B7FullRim
