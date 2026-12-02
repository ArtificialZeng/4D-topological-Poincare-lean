import H3OriginalMiddleEdges

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner

namespace Poincare4D.H3.OriginalMiddleEdge

/-- The full parameter interval supplied by the first corner radius. -/
def firstBand (r : ℝ) : Set ℝ := Icc 0 1 ∩ Iio r

/-- The full parameter interval supplied by the second corner radius. -/
def secondBand (r : ℝ) : Set ℝ := Icc 0 1 ∩ Ioi (1-r)

theorem firstBand_overlap {δ r : ℝ} (hδ : 0 < δ) :
    trim δ ∩ firstBand r = trim δ ∩ Iio r := by
  ext t
  constructor
  · rintro ⟨ht, _, hr⟩
    exact ⟨ht, hr⟩
  · rintro ⟨ht, hr⟩
    exact ⟨ht, Ioo_subset_Icc_self (trim_inside hδ ht), hr⟩

theorem secondBand_overlap {δ r : ℝ} (hδ : 0 < δ) :
    trim δ ∩ secondBand r = trim δ ∩ Ioi (1-r) := by
  ext t
  constructor
  · rintro ⟨ht, _, hr⟩
    exact ⟨ht, hr⟩
  · rintro ⟨ht, hr⟩
    exact ⟨ht, Ioo_subset_Icc_self (trim_inside hδ ht), hr⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}

/-- A common positive cut in the exact parameter space of the two charts.
The readouts hold on their whole certified bands, including the overlaps. -/
def CornerAlignment (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    (δ : ℝ) : Prop :=
  letI := (T.Nsmooth i 7).charts
  0 < δ ∧ δ < 1/2 ∧ δ < N₀.model.radius ∧ δ < N₁.model.radius ∧
  Icc (0 : ℝ) 1 ⊆ firstBand N₀.model.radius ∪ trim δ ∪ secondBand N₁.model.radius ∧
  δ ∈ trim δ ∩ firstBand N₀.model.radius ∧ 1-δ ∈ trim δ ∩ secondBand N₁.model.radius ∧
  (∀ t : unitInterval, t.val ∈ firstBand N₀.model.radius →
    N₀.model.chart ((t.val : ℂ),0) = sheetRead (B.d k) χd (descCurve C t.val) ∧
    N₀.model.chart (0,(t.val : ℂ)) = sheetRead (B.a j) χa (ascCurve C t.val)) ∧
  ∀ t : unitInterval, t.val ∈ secondBand N₁.model.radius →
    N₁.model.chart ((((unitInterval.symm t).val : ℝ) : ℂ),0) =
      sheetRead (B.d k) χd (descCurve C t.val) ∧
    N₁.model.chart (0,(((unitInterval.symm t).val : ℝ) : ℂ)) =
      sheetRead (B.a j) χa (ascCurve C t.val)

theorem corner_alignment (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1/2)
    (hd : letI := (T.Nsmooth i 7).charts; δ < N₀.model.radius)
    (ha : letI := (T.Nsmooth i 7).charts; δ < N₁.model.radius) :
    CornerAlignment N₀ N₁ δ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  have h₀ : δ ∈ trim δ := ⟨le_rfl, by linarith⟩
  have h₁ : 1-δ ∈ trim δ := ⟨by linarith, le_rfl⟩
  refine ⟨hδ,hhalf,hd,ha,?_,
    ⟨h₀,Ioo_subset_Icc_self (trim_inside hδ h₀),hd⟩,
    ⟨h₁,Ioo_subset_Icc_self (trim_inside hδ h₁),show 1-N₁.model.radius < 1-δ by linarith⟩,
    ?_,?_⟩
  · intro t ht
    by_cases hl : t < δ
    · exact Or.inl (Or.inl ⟨ht,hl.trans hd⟩)
    by_cases hr : 1-δ < t
    · exact Or.inr ⟨ht,by change 1-N₁.model.radius < t; linarith⟩
    exact Or.inl (Or.inr ⟨le_of_not_gt hl,le_of_not_gt hr⟩)
  · intro t ht
    exact ⟨(N₀.d_read t ht.2).trans (desc_boundary_read C t).symm,
      (N₀.a_read t ht.2).trans (asc_boundary_read C t).symm⟩
  · intro t ht
    let y := unitInterval.symm t
    have hy : y.val < N₁.model.radius := by
      change 1-t.val < N₁.model.radius
      have h := ht.2
      change 1-N₁.model.radius < t.val at h
      linarith
    constructor
    · have hr := N₁.d_read y hy
      change _ = physicalCircle C.pair _ at hr
      simpa [y, outwardParam] using hr.trans (by
        simpa [y, outwardParam] using (desc_boundary_read C t).symm)
    · exact (N₁.a_read y hy).trans (asc_boundary_read C t).symm

theorem rooms_between_corners (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁) :
    ∃ (δ : ℝ) (_V : OriginalRooms C δ), CornerAlignment N₀ N₁ δ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let m := min N₀.model.radius (min N₁.model.radius 1)
  have hm : 0 < m := lt_min N₀.model.radius_pos (lt_min N₁.model.radius_pos zero_lt_one)
  let δ := m/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdm : δ < m := by dsimp [δ]; linarith
  have hd : δ < N₀.model.radius := hdm.trans_le (min_le_left ..)
  have ha : δ < N₁.model.radius := hdm.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hm1 : m ≤ 1 := (min_le_right ..).trans (min_le_right ..)
  have hhalf : δ < 1/2 := by dsimp [δ]; linarith
  obtain ⟨V⟩ := original_rooms C δ hδ
  exact ⟨δ,V,corner_alignment N₀ N₁ hδ hhalf hd ha⟩

theorem rooms_from_admitted_corners
    {M : IntersectionAmbient (T.N i 7)} {O : OrientedSheets M B.d B.a}
    (C : BPairCertificate B first second χd χa ud vd ua va)
    (e₀ e₁ : OriginalLevelChart T i)
    (H₀ : OriginalHitAdmission O C false e₀) (H₁ : OriginalHitAdmission O C true e₁) :
    letI := (T.Nsmooth i 7).charts
    ∃ (F₀ : ActualGerms C false) (F₁ : ActualGerms C true),
      F₀.chart = e₀ ∧ F₁.chart = e₁ ∧
      ∃ (N₀ : ActualCorner C false F₀) (N₁ : ActualCorner C true F₁)
        (δ : ℝ) (_ : OriginalRooms C δ), CornerAlignment N₀ N₁ δ := by
  obtain ⟨F₀, h₀, ⟨N₀⟩⟩ := originalCorner_of_admission C false e₀ H₀
  obtain ⟨F₁, h₁, ⟨N₁⟩⟩ := originalCorner_of_admission C true e₁ H₁
  obtain ⟨δ,V,h⟩ := rooms_between_corners N₀ N₁
  exact ⟨F₀,F₁,h₀,h₁,N₀,N₁,δ,V,h⟩

end Poincare4D.H3.OriginalMiddleEdge
