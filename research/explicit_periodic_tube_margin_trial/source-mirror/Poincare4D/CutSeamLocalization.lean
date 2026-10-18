import Poincare4D.DumbbellBall

/-! Actual ambient localization at either complete cut-tube endpoint.
The neighborhood removes the image of all unwanted tube parameters and
the entire other foot. No coordinate, local-flatness, or collar input is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamLocalization
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology ActualParentKirbyBridge CutDumbbell

abbrev S3 := sphere (0 : ClosedCrossBall.E4) 1

theorem sphereTube_end (negative b : Bool) (w : CutGeneratorLift.NormalDisk negative) :
    CutTubeBoundary.sphereTube negative (endInclusion negative (b,w)) =
      CutParentCocore.sphereCocore negative b (tubeCutDisk negative w) := by
  cases b
  · exact CutTubeBoundary.sphereTube_zero negative w
  · exact CutTubeBoundary.sphereTube_one negative w

theorem disjoint_other_foot (negative b : Bool) :
    Disjoint (range (CutParentCocore.sphereCocore negative b))
      (range (CutParentCocore.sphereCocore negative (!b))) := by
  cases b
  · exact CutParentCocore.disjoint_sphereCocore negative
  · exact (CutParentCocore.disjoint_sphereCocore negative).symm

/-- The complement of the unwanted tube image, with the other entire foot removed. -/
def neighborhood (negative b : Bool) (U : Set (Cylinder negative)) : Set S3 :=
  (CutTubeBoundary.sphereTube negative '' Uᶜ)ᶜ ∩
    (range (CutParentCocore.sphereCocore negative (!b)))ᶜ

theorem isOpen_neighborhood (negative b : Bool) {U : Set (Cylinder negative)}
    (hU : IsOpen U) : IsOpen (neighborhood negative b U) :=
  ((CutTubeBoundary.isClosedEmbedding_sphereTube negative).isClosedMap _
    hU.isClosed_compl).isOpen_compl.inter
      (CutParentCocore.isClosedEmbedding_sphereCocore negative (!b)).isClosed_range.isOpen_compl

theorem endpoint_mem_neighborhood (negative b : Bool)
    (w : CutGeneratorLift.NormalDisk negative) {U : Set (Cylinder negative)}
    (hw : endInclusion negative (b,w) ∈ U) :
    CutParentCocore.sphereCocore negative b (tubeCutDisk negative w) ∈
      neighborhood negative b U := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hpe : p = endInclusion negative (b,w) :=
      (CutTubeBoundary.isClosedEmbedding_sphereTube negative).injective
        (he.trans (sphereTube_end negative b w).symm)
    exact hp (hpe.symm ▸ hw)
  · exact disjoint_left.mp (disjoint_other_foot negative b)
      (mem_range_self (tubeCutDisk negative w))

theorem tube_preimage_neighborhood_subset (negative b : Bool)
    (U : Set (Cylinder negative)) :
    CutTubeBoundary.sphereTube negative ⁻¹' neighborhood negative b U ⊆ U := by
  intro p hp
  by_contra hn
  exact hp.1 ⟨p,hn,rfl⟩

theorem disjoint_neighborhood_other_foot (negative b : Bool)
    (U : Set (Cylinder negative)) :
    Disjoint (neighborhood negative b U)
      (range (CutParentCocore.sphereCocore negative (!b))) := by
  exact disjoint_left.mpr (fun _ hx hy => hx.2 hy)

/-- A decomposition of the genuine complete joining adjunction image. -/
theorem mem_range_sphereInclusion_iff (negative : Bool) (x : S3) :
    x ∈ range (sphereInclusion negative) ↔
      x ∈ range (CutTubeBoundary.sphereTube negative) ∨
        ∃ b : Bool, x ∈ range (CutParentCocore.sphereCocore negative b) := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := (isQuotientMap_adjunctionMk
      (endInclusion negative) (footAttachment negative)).surjective p
    rcases q with q | ⟨b,q⟩
    · exact Or.inl ⟨q,(sphereInclusion_tube negative q).symm⟩
    · exact Or.inr ⟨b,q,(sphereInclusion_feet negative b q).symm⟩
  · rintro (⟨q,rfl⟩ | ⟨b,q,rfl⟩)
    · exact ⟨adjunctionCell (endInclusion negative) (footAttachment negative) q,
        sphereInclusion_tube negative q⟩
    · exact ⟨adjunctionLower (i := endInclusion negative) (footAttachment negative) (b,q),
        sphereInclusion_feet negative b q⟩

/-- The same range decomposition for the actual closed three-ball parameterization. -/
theorem mem_range_sphereBall_iff (negative : Bool) (x : S3) :
    x ∈ range (sphereBall negative) ↔
      x ∈ range (CutTubeBoundary.sphereTube negative) ∨
        ∃ b : Bool, x ∈ range (CutParentCocore.sphereCocore negative b) := by
  rw [range_sphereBall,mem_range_sphereInclusion_iff]

theorem mem_range_sphereBall_iff_of_mem_neighborhood (negative b : Bool)
    (U : Set (Cylinder negative)) {x : S3} (hx : x ∈ neighborhood negative b U) :
    x ∈ range (sphereBall negative) ↔
      x ∈ range (CutParentCocore.sphereCocore negative b) ∨
        x ∈ CutTubeBoundary.sphereTube negative '' U := by
  rw [mem_range_sphereBall_iff]
  constructor
  · rintro (⟨p,hp⟩ | ⟨c,hc⟩)
    · refine Or.inr ⟨p,?_,hp⟩
      apply tube_preimage_neighborhood_subset negative b U
      change CutTubeBoundary.sphereTube negative p ∈ neighborhood negative b U
      rw [hp]
      exact hx
    · by_cases hcb : c = b
      · exact Or.inl (hcb ▸ hc)
      · have hco : c = !b := by cases c <;> cases b <;> simp_all
        exact (hx.2 (hco ▸ hc)).elim
  · rintro (hc | ⟨p,hp,hpx⟩)
    · exact Or.inr ⟨b,hc⟩
    · exact Or.inl ⟨p,hpx⟩

theorem neighborhood_inter_sphereBall (negative b : Bool) (U : Set (Cylinder negative)) :
    neighborhood negative b U ∩ range (sphereBall negative) =
      neighborhood negative b U ∩
        (range (CutParentCocore.sphereCocore negative b) ∪
          CutTubeBoundary.sphereTube negative '' U) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1,(mem_range_sphereBall_iff_of_mem_neighborhood negative b U hx.1).mp hx.2⟩
  · intro hx
    exact ⟨hx.1,(mem_range_sphereBall_iff_of_mem_neighborhood negative b U hx.1).mpr hx.2⟩

/-- An actual open S3 neighborhood, with complete parameter and other-foot exclusion. -/
theorem exists_endpoint_neighborhood (negative b : Bool)
    (w : CutGeneratorLift.NormalDisk negative) (U : Set (Cylinder negative))
    (hU : IsOpen U) (hw : endInclusion negative (b,w) ∈ U) :
    ∃ V : Set S3, IsOpen V ∧
      CutParentCocore.sphereCocore negative b (tubeCutDisk negative w) ∈ V ∧
      CutTubeBoundary.sphereTube negative ⁻¹' V ⊆ U ∧
      Disjoint V (range (CutParentCocore.sphereCocore negative (!b))) ∧
      ∀ x ∈ V, x ∈ range (sphereBall negative) ↔
        x ∈ range (CutParentCocore.sphereCocore negative b) ∨
          x ∈ CutTubeBoundary.sphereTube negative '' U :=
  ⟨neighborhood negative b U,isOpen_neighborhood negative b hU,
    endpoint_mem_neighborhood negative b w hw,tube_preimage_neighborhood_subset negative b U,
    disjoint_neighborhood_other_foot negative b U,
    fun _ hx => mem_range_sphereBall_iff_of_mem_neighborhood negative b U hx⟩

end Poincare4D.CutSeamLocalization
