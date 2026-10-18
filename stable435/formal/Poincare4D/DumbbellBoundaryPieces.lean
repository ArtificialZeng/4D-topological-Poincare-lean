import Poincare4D.DumbbellBoundary

/-! The actual ball boundary read on the original entire tube and both feet.
In particular the attaching disks' interiors are ambient interior points
of the union, while every original transverse boundary circle is frontier. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutDumbbell
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualParentKirbyBridge

theorem longCylinderBall_mem_sphere_iff {δ : ℝ} (hδ : 0 < δ)
    (p : Icc (0 : ℝ) 3 × closedBall (0 : Plane) δ) :
    (CocoreCylinderCoordinates.longCylinderBall hδ p : CocoreBall.E3) ∈ sphere 0 1 ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 3 ∨ ‖(p.2 : Plane)‖ = δ := by
  change (CocoreBall.homeomorph ((CocoreCylinderCoordinates.homeomorph hδ).symm
    ((iccHomeoI 0 3 (by norm_num)) p.1,p.2)) : CocoreBall.E3) ∈ sphere 0 1 ↔ _
  rw [CocoreBall.homeomorph_mem_sphere_iff]
  unfold CocoreBall.boundaryPredicate
  rw [CocoreCylinderCoordinates.homeomorph_symm_height,
    CocoreCylinderCoordinates.homeomorph_symm_normal,iccHomeoI_apply_coe,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  have hr : 0 < normalRadius := by norm_num [normalRadius]
  have hn : (normalRadius / δ) * ‖(p.2 : Plane)‖ = normalRadius ↔
      ‖(p.2 : Plane)‖ = δ := by
    constructor
    · intro h
      field_simp at h
      nlinarith
    · intro h
      rw [h,div_mul_cancel₀ _ hδ.ne']
  rw [hn]
  constructor
  · rintro (h|h|h)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr h)
  · rintro (h|h|h)
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr (Or.inl (by rw [h]; norm_num))
    · exact Or.inr (Or.inr h)

/-- This includes both end times: the whole tube's frontier is exactly its
transverse boundary circle, with no additional frontier disk at either end. -/
theorem sphereTube_mem_frontier_iff (negative : Bool) (x : Cylinder negative) :
    CutTubeBoundary.sphereTube negative x ∈ frontier (range (sphereBall negative)) ↔
      ‖(x.2 : Plane)‖ = ExplicitPeriodicTube.radius negative := by
  rw [← sphereBall_tube negative x,sphereBall_mem_frontier_iff,
    ballHomeomorph_tube,longCylinderBall_mem_sphere_iff]
  change 1 + (x.1 : ℝ) = 0 ∨ 1 + (x.1 : ℝ) = 3 ∨
    ‖(x.2 : Plane)‖ = ExplicitPeriodicTube.radius negative ↔ _
  have h0 := x.1.property.1
  have h1 := x.1.property.2
  constructor
  · rintro (h|h|h)
    · linarith
    · linarith
    · exact h
  · exact fun h => Or.inr (Or.inr h)

theorem sphereTube_mem_interior_iff (negative : Bool) (x : Cylinder negative) :
    CutTubeBoundary.sphereTube negative x ∈ interior (range (sphereBall negative)) ↔
      ‖(x.2 : Plane)‖ < ExplicitPeriodicTube.radius negative := by
  have hr : CutTubeBoundary.sphereTube negative x ∈ range (sphereBall negative) :=
    ⟨_,sphereBall_tube negative x⟩
  have he := sphereTube_mem_frontier_iff negative x
  rw [(isClosedEmbedding_sphereBall negative).isClosed_range.frontier_eq,
    mem_sdiff,and_iff_right hr] at he
  have hw := mem_closedBall_zero_iff.mp x.2.property
  constructor
  · intro hi
    have hn : ‖(x.2 : Plane)‖ ≠ ExplicitPeriodicTube.radius negative :=
      fun h => (he.mpr h) hi
    exact lt_of_le_of_ne hw hn
  · intro hi
    by_contra hn
    exact hi.ne (he.mp hn)

/-- The same criterion on either original complete co-core; the coordinates
are its proved marked normalization, not an extra standard-position input. -/
theorem sphereCocore_mem_frontier_iff (negative b : Bool) (p : Cocore) :
    CutParentCocore.sphereCocore negative b p ∈ frontier (range (sphereBall negative)) ↔
      ((CocoreStandardAttachment.normalized negative p).1 : ℝ) = 0 ∨
      ‖((CocoreStandardAttachment.normalized negative p).2 : Plane)‖ =
        ExplicitPeriodicTube.radius negative := by
  rw [← sphereBall_feet negative b p,sphereBall_mem_frontier_iff,
    ballHomeomorph_feet,longCylinderBall_mem_sphere_iff]
  change (if b then 3 - ((CocoreStandardAttachment.normalized negative p).1 : ℝ)
      else ((CocoreStandardAttachment.normalized negative p).1 : ℝ)) = 0 ∨
    (if b then 3 - ((CocoreStandardAttachment.normalized negative p).1 : ℝ)
      else ((CocoreStandardAttachment.normalized negative p).1 : ℝ)) = 3 ∨
    ‖((CocoreStandardAttachment.normalized negative p).2 : Plane)‖ =
      ExplicitPeriodicTube.radius negative ↔ _
  have h1 := (CocoreStandardAttachment.normalized negative p).1.property.2
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
  · constructor
    · rintro (h|h|h)
      · exact Or.inl h
      · linarith
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · constructor
    · rintro (h|h|h)
      · linarith
      · exact Or.inl (by linarith)
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr h)

end Poincare4D.CutDumbbell
