import B7SectorActual
import B7SectorEmbedding

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7SectorSplice

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower physicalBoundary rootMark)
open GlobalSelfPlumbing (Ambient)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead B7Theorem42Actual
open SSRimCharts (polar norm_polar forwardNormal)
open B7RimGerm (graftPortSeam originalPortSeam rimPoint normalZeroSection)
open B7FullRim (placementHostCollar placementSourceCollar placedRadius)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
  {P : Scale} {r η : ℝ}

/-- Both cutoff plateaus occur on the actual collar. In particular, the
affine plateau includes an actual attaching ray point at every phase and angle. -/
theorem affine_annulus_on_seam (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) :
    ∃ d : ℝ, P.b < d ∧ d < η ∧
      let q : Ambient := ((τ : ℂ), polar (s'.delta - d) θ)
      q ∈ tube C' η ∧ ‖forwardNormal s'.delta q‖ = d ∧
        lift P s'.delta r q = ((τ : ℂ), polar (r - P.lam * d) θ) := by
  obtain ⟨d,hb,hd⟩ := exists_between F.b_lt
  have hdpos : 0 < d := P.a_pos.trans (P.a_lt_b.trans hb)
  have hδ : 0 < s'.delta - d := by linarith [F.source_lt,C'.ε_lt]
  let q : Ambient := ((τ : ℂ), polar (s'.delta - d) θ)
  have hσ : q.1.im = 0 := Complex.ofReal_im τ
  have hρ : ‖q.2‖ = s'.delta - d := norm_polar hδ.le θ
  have hn : ‖forwardNormal s'.delta q‖ = d := by
    rw [forwardNormal_norm]
    unfold B7RimGerm.radialDepth
    rw [hσ,hρ]
    have he : s'.delta - d - s'.delta = -d := by ring
    rw [he]
    simp [abs_of_nonneg hdpos.le]
  have hq : q ∈ tube C' η := by
    refine ⟨⟨?_,?_,Or.inl hσ.le⟩,?_⟩
    · rw [hσ,abs_zero]
      exact C'.ε_pos
    · rw [hρ]
      linarith [C'.ε_pos]
    · rwa [Set.mem_ofPred_eq,hn]
  refine ⟨d,hb,hd,hq,hn,?_⟩
  rw [lift_on_seam hσ (by linarith), hρ, show s'.delta - (s'.delta - d) = d by ring,
    R_far P hb.le]
  apply Prod.ext
  · exact congrArg Complex.ofReal (Complex.ofReal_re τ)
  change ((r - P.lam * d) / (s'.delta - d)) • ((s'.delta - d) • (Circle.exp θ : ℂ)) =
    (r - P.lam * d) • (Circle.exp θ : ℂ)
  rw [smul_smul,div_mul_cancel₀ _ hδ.ne']

/-- On every literal rim chart the inner plateau is the accepted map
with the very same positive scale used in the radial splice. -/
theorem rounded_agrees_window (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) (τ θ : ℝ) {q : Ambient} (hq : q ∈ tube C' η)
    (ha : ‖forwardNormal s'.delta q‖ ≤ P.a)
    (hw : C'.Γ q ∈ B7RimGerm.sourceDomain C' C τ θ r P.c) :
    formula C' C P r η (C'.Γ q) =
      B7RimGerm.localMap C' C τ θ r P.c ⟨C'.Γ q,hw⟩ := by
  obtain ⟨hm,he⟩ := rounded_agreement C' C F hq ha
  exact he.trans (B7FullRim.fullMap_window C' C τ θ r P.c P.c_pos.ne' ⟨C'.Γ q,hw⟩ hm)

/-- Exact original finite-stage consumer, with an open embedded splice and
its open protected restriction on the certified source and host collars. -/
def originalSpliceTarget : Prop :=
  ∀ (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3) (pin : BlockPin G)
    (p : PortIndex Q 0),
    let C' := placementSourceCollar h41 G pin p
    let C := placementHostCollar Q p
    let r := (originalPortSeam Q 2 p).delta / 2
    ∃ (P : Scale) (η : ℝ), P.lam = half Q p ∧ Fits P C' C r η ∧ IsOpen (domain C' η) ∧
      ∃ f : C(domain C' η, Stage Q 3), IsEmbedding f ∧
        (∀ (q : Ambient) (hq : q ∈ tube C' η),
          f ⟨C'.Γ q,⟨q,hq,rfl⟩⟩ =
            C.Γ (lift P (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta r q)) ∧
        (∀ x, f x ∉ physicalBoundary Q 3) ∧
        IsOpen (relativeDomain C' C P r η) ∧
        (∀ x ∈ relativeDomain C' C P r η,
          x ∉ range (rootMark (B7GraftSource.theorem42Tree h41 G pin) 3) ∧
          x ∉ normalZeroSection C' ∧ formula C' C P r η x ∉ range (rootMark Q 3) ∧
          formula C' C P r η x ∉ normalZeroSection C) ∧
        (∀ τ θ,
          let x := C'.Γ (rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 p).delta τ θ)
          ∃ hx : x ∈ relativeDomain C' C P r η,
            f ⟨x,hx.1.1⟩ = (actualPlacement h41 G pin).I.into x)

theorem originalSpliceTarget_holds : originalSpliceTarget := by
  intro h41 Q G pin p
  dsimp only
  let C' := placementSourceCollar h41 G pin p
  let C := placementHostCollar Q p
  obtain ⟨P,η,h,F⟩ := exists_original_fit h41 G pin p C'
  refine ⟨P,η,h,F,domain_open C' η,placedSplice h41 G pin p C' F,
    spliceMap_embedding C' C F, fun _ hq => formula_rep C' C F hq,?_,
    relativeDomain_open C' C F,fun _ hx => relativeDomain_avoids_sections C' C F hx,?_⟩
  · intro x
    obtain ⟨q,hq,hx⟩ := x.property
    change formula C' C P (placedRadius p) η x.val ∉ _
    rw [← hx]
    exact spliceMap_avoids_boundary C' C F hq
  · intro τ θ
    exact ⟨placed_relative_contains_rim h41 G pin p C' F τ θ,
      placedSplice_eq_placement_on_rim h41 G pin p C' F τ θ⟩

end Poincare4D.B7SectorSplice
