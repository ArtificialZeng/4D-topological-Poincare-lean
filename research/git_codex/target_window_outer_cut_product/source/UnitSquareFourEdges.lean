import UnitSquareBoundaryExtension

/-! Continuous four-edge assembly with explicit corner equations. Actual edge
images and injectivity are supplied separately by the geometric producers. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.UnitSquareBoundaryExtension
open Set Topology
variable {X : Type*} [TopologicalSpace X]

def fourEdges (floor outer ceiling central : C(unitInterval,X)) (p : boundary) : X :=
  if p.val.2=0 then floor p.val.1 else if p.val.2=1 then ceiling p.val.1
  else if p.val.1=0 then central p.val.2 else outer p.val.2

theorem fourEdges_floor (floor outer ceiling central : C(unitInterval,X))
    (p : boundary) (h : p.val.2=0) : fourEdges floor outer ceiling central p=floor p.val.1 := by
  simp [fourEdges,h]

theorem fourEdges_ceiling (floor outer ceiling central : C(unitInterval,X))
    (p : boundary) (h : p.val.2=1) : fourEdges floor outer ceiling central p=ceiling p.val.1 := by
  simp [fourEdges,h]

theorem fourEdges_central (floor outer ceiling central : C(unitInterval,X))
    (h00 : floor 0=central 0) (h01 : ceiling 0=central 1)
    (p : boundary) (h : p.val.1=0) : fourEdges floor outer ceiling central p=central p.val.2 := by
  by_cases ht0 : p.val.2=0
  · simp [fourEdges,ht0,h,h00]
  · by_cases ht1 : p.val.2=1
    · simp [fourEdges,ht1,h,h01]
    · simp [fourEdges,ht0,ht1,h]

theorem fourEdges_outer (floor outer ceiling central : C(unitInterval,X))
    (h10 : floor 1=outer 0) (h11 : ceiling 1=outer 1)
    (p : boundary) (h : p.val.1=1) : fourEdges floor outer ceiling central p=outer p.val.2 := by
  by_cases ht0 : p.val.2=0
  · simp [fourEdges,ht0,h,h10]
  · by_cases ht1 : p.val.2=1
    · simp [fourEdges,ht1,h,h11]
    · simp [fourEdges,ht0,ht1,h]

theorem continuous_fourEdges (floor outer ceiling central : C(unitInterval,X))
    (h00 : floor 0=central 0) (h10 : floor 1=outer 0)
    (h01 : ceiling 0=central 1) (h11 : ceiling 1=outer 1) :
    Continuous (fourEdges floor outer ceiling central) := by
  let S0 : Set boundary := {p | p.val.2=0}
  let S1 : Set boundary := {p | p.val.1=1}
  let S2 : Set boundary := {p | p.val.2=1}
  let S3 : Set boundary := {p | p.val.1=0}
  have hS0 : IsClosed S0 := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hS1 : IsClosed S1 := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hS2 : IsClosed S2 := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hS3 : IsClosed S3 := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have h0 : ContinuousOn (fourEdges floor outer ceiling central) S0 :=
    (floor.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
      (fun p hp => fourEdges_floor floor outer ceiling central p hp)
  have h1 : ContinuousOn (fourEdges floor outer ceiling central) S1 :=
    (outer.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      (fun p hp => fourEdges_outer floor outer ceiling central h10 h11 p hp)
  have h2 : ContinuousOn (fourEdges floor outer ceiling central) S2 :=
    (ceiling.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
      (fun p hp => fourEdges_ceiling floor outer ceiling central p hp)
  have h3 : ContinuousOn (fourEdges floor outer ceiling central) S3 :=
    (central.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      (fun p hp => fourEdges_central floor outer ceiling central h00 h01 p hp)
  have hc := ((h0.union_of_isClosed h1 hS0 hS1).union_of_isClosed h2 (hS0.union hS1) hS2).union_of_isClosed
    h3 ((hS0.union hS1).union hS2) hS3
  rw [← continuousOn_univ]
  apply hc.mono
  intro p _
  rcases p.property with h | h | h | h
  · exact Or.inr (Subtype.ext h)
  · exact Or.inl (Or.inl (Or.inr (Subtype.ext h)))
  · exact Or.inl (Or.inl (Or.inl (Subtype.ext h)))
  · exact Or.inl (Or.inr (Subtype.ext h))

/-- Assembly alone carries no claim of boundary bijectivity. -/
def fourEdgesMap (floor outer ceiling central : C(unitInterval,X))
    (h00 : floor 0=central 0) (h10 : floor 1=outer 0)
    (h01 : ceiling 0=central 1) (h11 : ceiling 1=outer 1) : C(boundary,X) :=
  ⟨fourEdges floor outer ceiling central,continuous_fourEdges floor outer ceiling central h00 h10 h01 h11⟩

end Poincare4D.UnitSquareBoundaryExtension
