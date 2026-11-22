import B7OffSeamChild
import B7OffSeamChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.B7OffSeam

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower SmoothStage rootMark RootTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead
open B7RimGerm (graftPortSeam originalPortSeam)
open B7FullRim (placedRadius)
open B7Thinning B7BBranch B7Theorem42Actual
open B7SectorSplice (Scale Fits domain formula)
open SSRimCharts (norm_polar rimChart)
open SSLeafCrossing (crossingPatch)

variable {Q : LevelTree}

/-- Pairwise disjoint open host rooms for all original branch carriers. -/
theorem exists_branchRooms (Q : LevelTree) :
    ∃ U : PortIndex Q 0 → Set (Stage Q 3),
      (∀ a, IsOpen (U a) ∧ branchSet Q 2 a ⊆ U a) ∧
      Pairwise (fun a b => Disjoint (U a) (U b)) := by
  classical
  have hc (a : PortIndex Q 0) : IsCompact (branchSet Q 2 a) := by
    rw [← B7A.into_range]
    exact isCompact_range (B7A.into Q a 2).continuous
  have hsep (a b : PortIndex Q 0) (hne : a ≠ b) :
      SeparatedNhds (branchSet Q 2 a) (branchSet Q 2 b) :=
    SeparatedNhds.of_isCompact_isCompact (hc a) (hc b) (branchSet_pairwise_disjoint Q 2 hne)
  choose V W hV hW hKV hKW hd using hsep
  let U (a : PortIndex Q 0) :=
    (⋂ b : {b : PortIndex Q 0 // a ≠ b}, V a b.val b.property) ∩
      (⋂ b : {b : PortIndex Q 0 // b ≠ a}, W b.val a b.property)
  refine ⟨U,?_,?_⟩
  · intro a
    refine ⟨(isOpen_iInter_of_finite fun (b : {b : PortIndex Q 0 // a ≠ b}) => hV a b.val b.property).inter
      (isOpen_iInter_of_finite fun (b : {b : PortIndex Q 0 // b ≠ a}) => hW b.val a b.property),?_⟩
    intro x hx
    exact ⟨mem_iInter.mpr fun (b : {b : PortIndex Q 0 // a ≠ b}) => hKV a b.val b.property hx,
      mem_iInter.mpr fun (b : {b : PortIndex Q 0 // b ≠ a}) => hKW b.val a b.property hx⟩
  · intro a b hab
    exact (hd a b hab).mono (inter_subset_left.trans (iInter_subset _ ⟨b,hab⟩))
      (inter_subset_right.trans (iInter_subset _ ⟨a,hab⟩))

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
  (a : PortIndex Q 0)

theorem exists_sourceChildRoom :
    ∃ U : Set (Stage (OldSource h41 G pin) 3), IsOpen U ∧
      B7GraftSource.into Q (ChildTree h41 G pin) a 2 ⁻¹' U = childRoom h41 G pin a :=
  (B7GraftSource.into_embedding Q (ChildTree h41 G pin) a 2).isInducing.isOpen_iff.mp
    (childRoom_open h41 G pin a)

variable {B' : StageBase (OldSource h41 G pin) 3}
  (C' : SeamCollar B' (graftPortSeam Q (ChildTree h41 G pin) 2 a))
variable {P : Scale} {η : ℝ}

/-- A single ambient source room contains the whole marked rim and reads
exactly the old child's pre-cutoff room on the selected child image. -/
theorem exists_sourceChildRoom_contains_rim :
    ∃ U : Set (Stage (OldSource h41 G pin) 3), IsOpen U ∧
      B7GraftSource.into Q (ChildTree h41 G pin) a 2 ⁻¹' U = childRoom h41 G pin a ∧
      ∀ τ θ,
        C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ) ∈ U := by
  obtain ⟨U,hU,he⟩ := exists_sourceChildRoom h41 G pin a
  refine ⟨U,hU,he,?_⟩
  intro τ θ
  let T := ChildTree h41 G pin
  let s' := graftPortSeam Q T 2 a
  let q := B7RimGerm.rimPoint s'.delta τ θ
  have hδ : 0 < s'.delta := C'.ε_pos.trans C'.ε_lt
  have hρ : ‖q.2‖ = s'.delta := norm_polar hδ.le θ
  obtain ⟨u,_,_,hu⟩ := C'.seam q (B7RimGerm.rimPoint_mem C' τ θ).1.1
    (Complex.ofReal_im τ) hρ.le
  let e := B7RimGerm.graftPortSeam_count Q T 2 a
  let t := Thm51Rows34.castTorus e u
  have hread := B7RimGerm.graftPortSeam_childMark Q T 2 a t
  change s'.childMark (Thm51Rows34.castTorus e.symm (Thm51Rows34.castTorus e u)) = _ at hread
  rw [Row4Design.castTorus_symm] at hread
  change C'.Γ q ∈ U
  rw [hu,hread]
  change rootMark (T a) 2 t ∈ B7GraftSource.into Q T a 2 ⁻¹' U
  rw [he]
  exact childRoom_contains_mark h41 G pin a t

def bothRoom (V : Set (Stage Q 3)) : Set (Stage (OldSource h41 G pin) 3) :=
  (domain C' η ∩ formula C' (oldHost a) P (placedRadius a) η ⁻¹' V) ∩
    oldMap h41 G pin ⁻¹' V

theorem bothRoom_open (F : Fits P C' (oldHost a) (placedRadius a) η)
    {V : Set (Stage Q 3)} (hV : IsOpen V) :
    IsOpen (bothRoom h41 G pin a C' (P := P) (η := η) V) :=
  ((B7SectorSplice.formula_continuousOn C' (oldHost a) F).isOpen_inter_preimage
    (B7SectorSplice.domain_open C' η) hV).inter
    (hV.preimage (oldMap h41 G pin).continuous)

theorem bothRoom_contains_rim (F : Fits P C' (oldHost a) (placedRadius a) η)
    {V : Set (Stage Q 3)} (hV : branchSet Q 2 a ⊆ V) (τ θ : ℝ) :
    C'.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ) ∈
      bothRoom h41 G pin a C' (P := P) (η := η) V := by
  let q := B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ
  let z := B7RimGerm.rimPoint (placedRadius a) τ θ
  let C := oldHost a
  have hr := B7FullRim.placedRadius_pos a
  have hρ : ‖z.2‖ ≤ (originalPortSeam Q 2 a).delta :=
    (norm_polar hr.le θ).trans_le (B7FullRim.placedRadius_lt a).le
  have hσ : z.1.im = 0 := Complex.ofReal_im τ
  have hm : z ∈ seamModel (originalPortSeam Q 2 a).delta C.ε := by
    refine ⟨?_,hρ.trans_lt (lt_add_of_pos_right _ C.ε_pos),Or.inr hρ⟩
    simpa [hσ] using C.ε_pos
  have hz : C.Γ z ∈ V := by
    apply hV
    have hb := (gamma_mem_branch_iff C rfl hm).2 ⟨hσ.ge,hρ⟩
    simpa only [show originalPortSeam Q 2 a = theorem42RootSeam Q a from rfl,
      seamPort_theorem42RootSeam] using hb
  have hη := P.a_pos.trans (P.a_lt_b.trans F.b_lt)
  refine ⟨⟨⟨q,B7SectorSplice.rim_in_tube C' hη τ θ,rfl⟩,?_⟩,?_⟩
  · change formula C' C P (placedRadius a) η (C'.Γ q) ∈ V
    rwa [B7SectorSplice.formula_rim C' C F τ θ]
  · have he := B7SectorSplice.placedSplice_eq_placement_on_rim h41 G pin a C' F τ θ
    dsimp only at he
    change formula C' C P (placedRadius a) η (C'.Γ q) = oldMap h41 G pin (C'.Γ q) at he
    change oldMap h41 G pin (C'.Γ q) ∈ V
    rw [← he,B7SectorSplice.formula_rim C' C F τ θ]
    exact hz

/-- The same accepted four-dimensional rank restricts to each disjoint
room, with the actual chart-membership premises retained. -/
theorem bothRoom_rank (F : Fits P C' (oldHost a) (placedRadius a) η)
    (A' : SmoothStage (OldSource h41 G pin) 3) (A : SmoothStage Q 3)
    (hS : ∀ τ θ, rimChart C' τ θ ∈ A'.charts.atlas)
    (hQ : ∀ τ, (crossingPatch (oldHost a) τ).half ∈ A.charts.atlas)
    (V : Set (Stage Q 3)) :
    letI := A'.charts
    letI := A.charts
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (formula C' (oldHost a) P (placedRadius a) η)
        (bothRoom h41 G pin a C' (P := P) (η := η) V) ∧
      ∀ x ∈ bothRoom h41 G pin a C' (P := P) (η := η) V, Injective
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) (formula C' (oldHost a) P (placedRadius a) η) x) := by
  let := A'.charts
  let := A.charts
  have h := B7SpliceRank.rankTarget_holds C' (oldHost a) F A' A hS hQ
  exact ⟨h.1.mono (fun _ hx => hx.1.1),fun x hx => h.2 x hx.1.1⟩

omit C' in
/-- The canonical-atlas option still starts at the same marked point,
inside the original old placement's actual crossing room. -/
theorem canonical_rim_in_oldRoom
    (F : Fits P (ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 a))
      (ActualExplicitSeam.collar (originalPortSeam Q 2 a)) (placedRadius a) η) (τ θ : ℝ) :
    let C₁ := ActualExplicitSeam.collar (graftPortSeam Q (ChildTree h41 G pin) 2 a)
    let C₂ := ActualExplicitSeam.collar (originalPortSeam Q 2 a)
    let x := C₁.Γ (B7RimGerm.rimPoint (graftPortSeam Q (ChildTree h41 G pin) 2 a).delta τ θ)
    formula C₁ C₂ P (placedRadius a) η x = oldMap h41 G pin x ∧
      x ∈ rootRoom h41 G pin a τ :=
  ⟨B7SpliceRank.canonicalOriginal_eq_on_rim h41 G pin a F τ θ,
    rootRoom_contains_rim h41 G pin a _ τ θ⟩

end Poincare4D.B7OffSeam
