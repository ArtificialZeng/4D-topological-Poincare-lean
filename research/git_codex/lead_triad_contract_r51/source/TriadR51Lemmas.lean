import TriadContractR51Target

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR51
open CompactTriadInterface TriadContractR3

variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
  [ChartedSpace (EuclideanHalfSpace 4) U]

/-- Forget only the bottom normalization; all R5 fields are retained. -/
def OneTriad51.toOneTriad5 (T : OneTriad51 A B X L U) :
    TriadContractR5.OneTriad5 A B X L U where
  compact := T.compact
  hausdorff := T.hausdorff
  manifold := T.manifold
  lower_manifold := T.lower_manifold
  upper_manifold := T.upper_manifold
  faces := T.faces
  lowerCollar := T.lowerCollar
  upperCollar := T.upperCollar
  resident := T.resident
  filtration := T.filtration
  sides := T.sides.toSides
  boundary_eq := T.boundary_eq
  face_normal_form := T.face_normal_form
  sideCollar := T.sideCollar
  sideCollars := T.sideCollars
  lower_edge := T.lower_edge
  upper_edge := T.upper_edge
  homology := T.homology
  classes := T.classes
  marks := T.marks
  regular := T.regular
  horizontal := T.horizontal
  twoSmooth := T.twoSmooth
  threeSmooth := T.threeSmooth
  two_cells_smooth := T.two_cells_smooth
  three_cells_smooth := T.three_cells_smooth
  two_cells_tangent := T.two_cells_tangent
  three_cells_tangent := T.three_cells_tangent
  two_attach_smooth := T.two_attach_smooth
  three_attach_smooth := T.three_attach_smooth
  two_foot_smooth := T.two_foot_smooth
  two_free_smooth := T.two_free_smooth
  three_foot_smooth := T.three_foot_smooth
  three_free_smooth := T.three_free_smooth

theorem OneTriad51.toOneTriad5_boundary (T : OneTriad51 A B X L U) :
    T.toOneTriad5.boundary = T.boundary := rfl

theorem OneTriad51.toOneTriad5_side (T : OneTriad51 A B X L U) :
    T.toOneTriad5.sides.side = T.sides.side := rfl

variable {FX : Faces X} {D : Filtration (A := A) (B := B) FX}

/-- A characteristic initial point is on the stage side exactly when its
composite inclusion is on the final side. -/
theorem Sides.initial_mem_iff (S : Sides D) (a : A) :
    a ∈ S.initialSide ↔
      D.threeLayer.inclusion (D.twoLayer.inclusion a) ∈ S.side := by
  constructor
  · exact S.initial_in_side a
  · intro h
    rw [S.three_side] at h
    obtain ⟨b,hb,hbEq⟩ := h
    rw [S.two_side] at hb
    obtain ⟨a',ha',haEq⟩ := hb
    rw [← haEq] at hbEq
    have he := D.twoLayer.inclusion_embedding.injective
      (D.threeLayer.inclusion_embedding.injective hbEq)
    exact he ▸ ha'

/-- M2: on the initial lower face, the filtration product detects exactly
the stage side via membership of its base coordinate in the final side.
No compatibility of the two whole-stage product charts is assumed. -/
theorem Sides.initial_mem_iff_filtration_base (S : Sides D) (a : A)
    (ha : a ∈ D.initialFaces.lower) :
    a ∈ S.initialSide ↔ (D.initialProduct a).1.val ∈ S.side := by
  rw [S.initial_mem_iff, D.initial_bottom a ha]

/-- M1 and M2 together: the horizontal coordinates of the two initial
products agree on the initial lower edge. -/
theorem Sides.initialProduct_base_eq (S : Sides D) (a : S.initialSide)
    (ha : a.val ∈ D.initialFaces.lower) :
    (S.initialProduct a).1.val = (D.initialProduct a.val).1.val := by
  let x := D.threeLayer.inclusion (D.twoLayer.inclusion a.val)
  have hx : x ∈ FX.lower := by
    rw [show x = (D.initialProduct a.val).1.val from D.initial_bottom a.val ha]
    exact (D.initialProduct a.val).1.property
  have hb := S.product_bottom ⟨x,S.initial_in_side a.val a.property,hx⟩
  have hh := S.initial_horizontal a
  exact (congrArg Subtype.val (hh.symm.trans (congrArg Prod.fst hb))).trans
    (D.initial_bottom a.val ha)

/-- Set form of M2 on the initial lower face. -/
theorem Sides.initialSide_inter_lower_eq (S : Sides D) :
    S.initialSide ∩ D.initialFaces.lower =
      {a : A | a ∈ D.initialFaces.lower ∧ (D.initialProduct a).1.val ∈ S.side} := by
  ext a
  constructor
  · rintro ⟨hs,hl⟩
    exact ⟨hl,(S.initial_mem_iff_filtration_base a hl).mp hs⟩
  · rintro ⟨hl,hb⟩
    exact ⟨(S.initial_mem_iff_filtration_base a hl).mpr hb,hl⟩

end Poincare4D.TriadContractR51
