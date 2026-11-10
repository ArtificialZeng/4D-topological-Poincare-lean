import HoleCGeometry

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient levelProd levelProd_apply)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
  {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step}

/-- Strictly inward ray points are interior points of the ambient closed hole. -/
theorem holeRay_mem_interior_closedHole {r₀ lam : ℝ} (hr : r₀ < 2) (h0 : 0 < lam) (h1 : lam < 1)
    {X : Ambient} (hX : X ∈ faceModel e) (hXr : ‖X.2.2‖ ≤ r₀) :
    holeRay e p lam X ∈ interior (closedHole e p) := by
  let V : Set Ambient := {Z | ‖Z.2.2‖ < 2 ∧ Z.2.1 ∈ Ioo (leftEndpoint e) (rightEndpoint e)}
  let k := levelProd (pathChart p) (Homeomorph.refl ℝ)
  have hV : IsOpen V :=
    (isOpen_lt ((continuous_snd.comp continuous_snd).norm) continuous_const).inter
      (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  have hVs : V ⊆ k.source := by
    intro Z hZ
    exact openT_subset_pathChart_source p ⟨mem_univ _, mem_ball_zero_iff.2 hZ.1⟩
  have hVk : IsOpen (k '' V) := k.isOpen_image_of_subset_source hV hVs
  have hsub : k '' V ⊆ closedHole e p := by
    rintro _ ⟨Z, hZ, rfl⟩
    change levelProd (pathChart p) (Homeomorph.refl ℝ) Z ∈ closedHole e p
    rw [levelProd_apply, pathChart_apply]
    exact lift4_mem_closedHole p hZ.1.le ⟨hZ.2.1.le, hZ.2.2.le⟩
  apply interior_maximal hsub hVk
  refine ⟨holeHom (lastSign p) (gapCentre e) lam X, ?_, ?_⟩
  · refine ⟨norm_holeHom_lt _ _ hr h0 (by linarith) hXr, ?_⟩
    have hj := gapHalfWidth_pos e
    have hc := gapCentre_eq e
    have hw := gapHalfWidth_eq e
    change leftEndpoint e < gapCentre e + lam * (X.2.1 - gapCentre e) ∧
      gapCentre e + lam * (X.2.1 - gapCentre e) < rightEndpoint e
    rcases face_height hX with hh | hh <;> rw [hh] <;> constructor <;> nlinarith
  · rw [levelProd_apply, pathChart_apply]
    rfl

/-- Open singleton fibres transfer interior membership to the hole image in the C quotient. -/
theorem holeCParam_mem_interior_image (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hp : p ∈ P e) {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc)
    (hqc : IsHoleCQuotient P θ e p qc) {x : Ambient}
    (hx : x ∈ holeCSingletonLocus P θ e p) (hxH : x ∈ interior (closedHole e p)) :
    qc (coreProj x) ∈ interior (qc '' holeSet e p) := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  let O : Set ↥coreK := {z | (z : Ambient) ∈ holeCSingletonLocus P θ e p ∩ interior (closedHole e p)}
  have hO : IsOpen O := ((isOpen_holeCSingletonLocus hP hne hρ hF hp).inter isOpen_interior).preimage
    continuous_subtype_val
  have himg : IsOpen (qc '' O) := Poincare4D.QuotientChart.isOpen_image_of_singleton_fibres
    hqc.1 hqc.2.1 hO (fun z hz y hy => holeCQuotient_singleton qc hqc hP hz.1 y hy)
  have hsub : qc '' O ⊆ qc '' holeSet e p := image_mono (fun z hz =>
    show (z : Ambient) ∈ closedHole e p from interior_subset hz.2)
  apply interior_maximal hsub himg
  refine ⟨coreProj x, ?_, rfl⟩
  change (coreProj x : Ambient) ∈ holeCSingletonLocus P θ e p ∩ interior (closedHole e p)
  rw [coreProj_of_mem (coreU_subset_coreK hx.1.1)]
  exact ⟨hx, hxH⟩

/-- An outward ray point cannot enter the hole image through the C quotient. -/
theorem holeCParam_notMem_image {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc)
    (hqc : IsHoleCQuotient P θ e p qc) {lam : ℝ} (h1 : 1 < lam) {X : Ambient}
    (hX : X ∈ faceModel e) (hcore : holeRay e p lam X ∈ coreK)
    (hD : holeRay e p lam X ∉ placedDisk p (θ e p)) :
    holeCParam qc e p lam X ∉ qc '' holeSet e p := by
  have hH : holeRay e p lam X ∉ closedHole e p := by
    intro hh
    exact (not_le.2 h1) ((holeRay_height_mem_iff p hX (by linarith)).1 hh.2)
  rintro ⟨y, hy, heq⟩
  have hrel := (hqc.2.2 (coreProj (holeRay e p lam X)) y).1 heq.symm
  rw [coreProj_of_mem hcore] at hrel
  rcases hrel with h | hd | hh
  · apply hH
    rw [show holeRay e p lam X = (y : Ambient) from h]
    exact hy
  · exact hD hd.1
  · exact hH hh.1

end Poincare4D.IdealDesign
