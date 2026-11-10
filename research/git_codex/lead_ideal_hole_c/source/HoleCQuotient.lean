import IdealStepThreeTarget
import IdealHoleCone
import IdealHoleE
import QuotientChart
import RelLevelPair

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)
open Poincare4D.CompactQuotient (compactQuotient_holds)

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
  {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step}

/-- The open locus on which the C decomposition has singleton classes. -/
def holeCSingletonLocus (P : List Bool → Set (List Step))
    (θ : List Bool → List Step → ℝ × ℝ → ℝ) (e : List Bool) (p : List Step) : Set Ambient :=
  coreU ∩ (placedDisk p (θ e p))ᶜ ∩
    {x | x ∈ closedHole e p ∧ ∀ n : ℕ, SameStagePiece P n x x}ᶜ

theorem isOpen_holeCSingletonLocus (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hp : p ∈ P e) : IsOpen (holeCSingletonLocus P θ e p) := by
  have hWh : IsClosed {x : Ambient | ∀ n : ℕ, SameStagePiece P n x x} := by
    have heq : {x : Ambient | ∀ n : ℕ, SameStagePiece P n x x} =
        ⋂ n : ℕ, (fun x : Ambient => (x, x)) ⁻¹' {q | SameStagePiece P n q.1 q.2} := by
      ext x
      simp
    rw [heq]
    exact isClosed_iInter fun n => (isClosed_ssp hP n).preimage (continuous_id.prodMk continuous_id)
  exact (isOpen_coreU.inter (isCompact_placedDisk hP hne hρ hF hp).isClosed.isOpen_compl).inter
    ((isCompact_closedHole e p).isClosed.inter hWh).isOpen_compl

/-- A relation starting at the open singleton locus is equality. -/
theorem holeCRel_eq_of_mem_singletonLocus (hP : IsPathDesign P) {x y : Ambient}
    (hx : x ∈ holeCSingletonLocus P θ e p) (hxy : HoleCRel P θ e p x y) : x = y := by
  rcases hxy with h | hD | ⟨hH, hs⟩
  · exact h
  · exact (hx.1.2 hD.1).elim
  · exact (hx.2 ⟨hH, fun n => ssp_left (hs n)⟩).elim

/-- The quotient fibres through the open locus are singleton, including points outside the locus. -/
theorem holeCQuotient_singleton {Xc : Type} [TopologicalSpace Xc]
    (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc) (hP : IsPathDesign P)
    {x : ↥coreK} (hx : (x : Ambient) ∈ holeCSingletonLocus P θ e p)
    (y : ↥coreK) (hy : qc y = qc x) : y = x := by
  apply Subtype.ext
  exact (holeCRel_eq_of_mem_singletonLocus hP hx ((hqc.2.2 x y).1 hy.symm)).symm

/-- Positive rays away from ratio one lie in the singleton locus. -/
theorem holeRay_mem_singletonLocus (hP : IsPathDesign P) {r₀ δ lam : ℝ}
    (hr : r₀ ≤ 2) (hdisk : ∀ X ∈ placedDisk p (θ e p), (X.1, X.2.2) ∈ pathMap p ''
      Poincare4D.BingShrinking.Whitehead.stageT →
      X.2.1 = gapCentre e ∨ ∀ y ∈ closedGap e, δ ≤ |X.2.1 - y|)
    (hδ : 0 < δ) (h0 : 0 < lam) (hlr : lam ≤ 1 + (2 - r₀) / 4)
    (hl2 : lam ≤ 2) (hld : (lam - 1) * gapHalfWidth e < δ) (hne1 : lam ≠ 1)
    {X₀ : Ambient} (hX : X₀ ∈ faceModel e) (hXr : ‖X₀.2.2‖ ≤ r₀) :
    holeRay e p lam X₀ ∈ holeCSingletonLocus P θ e p := by
  refine ⟨⟨holeRay_mem_coreU hr h0 hlr hl2 hX hXr,
    holeRay_notMem_disk hr hdisk hδ h0 hlr hld hX hXr⟩, ?_⟩
  rintro ⟨hH, hs⟩
  have hend := endpoint_of_mem_stages hP hs hH.2
  have hj := gapHalfWidth_pos e
  have hc := gapCentre_eq e
  have hw := gapHalfWidth_eq e
  have hh := holeRay_height e p lam X₀
  rcases face_height hX with h | h <;> rcases hend with he | he <;>
    rw [h] at hh <;> apply hne1 <;> nlinarith

/-- Inclusion of the open core as an open partial homeomorphism with total map `coreProj`. -/
def coreInclusionChart : OpenPartialHomeomorph Ambient ↥coreK where
  toFun := coreProj
  invFun := Subtype.val
  source := coreU
  target := {x | (x : Ambient) ∈ coreU}
  map_source' := by
    intro x hx
    change (coreProj x : Ambient) ∈ coreU
    rw [coreProj_of_mem (coreU_subset_coreK hx)]
    exact hx
  map_target' := fun _ hx => hx
  left_inv' := by
    intro x hx
    rw [coreProj_of_mem (coreU_subset_coreK hx)]
  right_inv' := by
    intro x _
    exact coreProj_of_mem x.2
  open_source := isOpen_coreU
  open_target := isOpen_coreU.preimage continuous_subtype_val
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : coreU.domRestrict coreProj =
        fun x : ↥coreU => (⟨(x : Ambient), coreU_subset_coreK x.2⟩ : ↥coreK) := by
      funext x
      exact coreProj_of_mem (coreU_subset_coreK x.2)
    rw [heq]
    exact Continuous.subtype_mk continuous_subtype_val _
  continuousOn_invFun := continuous_subtype_val.continuousOn

/-- Passing the open singleton locus through a C quotient gives an ambient chart. -/
theorem exists_holeCQuotientChart (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hρ : ∀ e, ρ e < rightEndpoint e - leftEndpoint e) (hF : IsDiskFamily P ρ ε κ W θ)
    (hp : p ∈ P e) {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc)
    (hqc : IsHoleCQuotient P θ e p qc) :
    ∃ k : OpenPartialHomeomorph Ambient Xc,
      k.source = holeCSingletonLocus P θ e p ∧ ∀ x : Ambient, k x = qc (coreProj x) := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  obtain ⟨k, hkS, -, hk⟩ := Poincare4D.QuotientChart.quotientChart_holds qc hqc.1 hqc.2.1
    {x : ↥coreK | (x : Ambient) ∈ holeCSingletonLocus P θ e p}
    ((isOpen_holeCSingletonLocus hP hne hρ hF hp).preimage continuous_subtype_val)
    (fun x hx y hy => holeCQuotient_singleton qc hqc hP hx y hy)
  refine ⟨coreInclusionChart.trans k, ?_, fun x => hk (coreProj x)⟩
  rw [OpenPartialHomeomorph.trans_source, hkS]
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    change (coreProj x : Ambient) ∈ holeCSingletonLocus P θ e p at hx'
    rw [coreProj_of_mem (coreU_subset_coreK hx)] at hx'
    exact hx'
  · intro hx
    refine ⟨hx.1.1, ?_⟩
    change (coreProj x : Ambient) ∈ holeCSingletonLocus P θ e p
    rw [coreProj_of_mem (coreU_subset_coreK hx.1.1)]
    exact hx

/-- The factor map between the two given quotients, with surjectivity and the hole-image identity. -/
theorem exists_holeCFactor (hP : IsPathDesign P) (hp : p ∈ P e) {r₀ lam₁ : ℝ}
    (hmargin : ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
      ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀)
    (hlam : 1 ≤ lam₁) {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm]
    (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc)
    (qm : ↥coreK → Xm) (hqm : IsHoleModQuotient P θ e p lam₁ qm) :
    ∃ a : Xc → Xm, Continuous a ∧ Function.Surjective a ∧
      (∀ x, a (qc x) = qm x) ∧ a '' (qc '' holeSet e p) = qm '' holeSet e p := by
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  obtain ⟨a, ha, haq⟩ := compactQuotient_holds.2.2 qc qm hqc.1 hqc.2.1 hqm.1
    (fun x y hxy => (hqm.2.2 x y).2
      (holeCRel_subset_mod hP hp hmargin hlam ((hqc.2.2 x y).1 hxy)))
  refine ⟨a, ha, ?_, haq, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := hqm.2.1 z
    exact ⟨qc x, haq x⟩
  · rw [← image_comp]
    congr 1
    funext x
    exact haq x

/-- The hole image in any C quotient is closed. -/
theorem isClosed_holeCImage {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc)
    (hqc : IsHoleCQuotient P θ e p qc) : IsClosed (qc '' holeSet e p) := by
  have hH : IsClosed (holeSet e p) :=
    (isCompact_closedHole e p).isClosed.preimage continuous_subtype_val
  letI : CompactSpace ↥coreK := isCompact_iff_compactSpace.1 isCompact_coreK
  exact (hH.isCompact.image hqc.1).isClosed

end Poincare4D.IdealDesign
