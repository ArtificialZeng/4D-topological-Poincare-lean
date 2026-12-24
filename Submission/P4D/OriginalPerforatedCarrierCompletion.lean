import Submission.P4D.Port436
import Submission.P4D.OriginalPerforatedCarrier

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Completion of DS057's original seven-conclusion carrier contract.
The three proven original terminals and TopFaces are imported unchanged.
The helper proofs below adapt DeepSeek's DRAFT-part2 at 755f9bd8. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
namespace DS057OriginalPerforatedCarrier

/-- The shell is exactly the sphere-retaining chart image of the unit closed ball
with the inner ball removed. -/
theorem shell_eq
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (χ : OpenPartialHomeomorph Euclidean4 M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (hsrc : ∀ s, (c s).source = univ)
    (hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (ρ : TopFaces S L → ℝ) (hρhalf : ∀ s, ρ s < 1/2) (s : TopFaces S L) :
    (χ '' cell R s.val) \ (χ '' (c s '' ball (0 : Euclidean4) (ρ s))) =
      χ '' (c s '' (closedBall (0 : Euclidean4) 1 \ ball (0 : Euclidean4) (ρ s))) := by
  classical
  have hinjC : Function.Injective (c s) := by
    intro a b hab
    exact (c s).injOn (by rw [hsrc s]; exact Set.mem_univ a)
      (by rw [hsrc s]; exact Set.mem_univ b) hab
  have hinner : c s '' (closedBall (0 : Euclidean4) 1 \ ball (0 : Euclidean4) (ρ s)) =
      cell R s.val \ c s '' ball (0 : Euclidean4) (ρ s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨by rw [← hunit s]; exact ⟨x, hx1, rfl⟩, ?_⟩
      rintro ⟨z, hz, hzy⟩
      exact hx2 (by rw [← hinjC hzy]; exact hz)
    · rintro ⟨hycell, hyball⟩
      rw [← hunit s] at hycell
      obtain ⟨x, hx1, rfl⟩ := hycell
      exact ⟨x, ⟨hx1, fun hxb => hyball ⟨x, hxb, rfl⟩⟩, rfl⟩
  rw [hinner]
  ext y
  constructor
  · rintro ⟨⟨x, hxc, rfl⟩, hyb⟩
    exact ⟨x, ⟨hxc, fun hxb => hyb ⟨x, hxb, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxc, hxb⟩, rfl⟩
    refine ⟨⟨x, hxc, rfl⟩, ?_⟩
    intro hcontra
    obtain ⟨w, hw, hwx⟩ := hcontra
    have hwsrc : w ∈ χ.source := by
      apply hCell s.val s.property.1
      obtain ⟨zz, hzz, rfl⟩ := hw
      rw [← hunit s]
      refine ⟨zz, ?_, rfl⟩
      rw [mem_ball, dist_zero_right] at hzz
      rw [mem_closedBall, dist_zero_right]
      linarith [hρhalf s]
    have hxsrc : x ∈ χ.source := hCell s.val s.property.1 hxc
    have hwx' : w = x := χ.injOn hwsrc hxsrc hwx
    exact hxb (hwx' ▸ hw)

/-- The low-prefix carrier is disjoint from the closed top-cell holes. -/
theorem carrier_disjoint_closedHole
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (m : ℕ)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (hsrc : ∀ s, (c s).source = univ)
    (hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (_hρ : ∀ s, 0 < ρ s) (hρhalf : ∀ s, ρ s < 1/2) :
    Disjoint (manifoldCarrier R S L order χ D m)
      (⋃ s : TopFaces S L, χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))) := by
  classical
  rw [Set.disjoint_left]
  intro y hyA hyU
  obtain ⟨s, hyS⟩ := Set.mem_iUnion.mp hyU
  obtain ⟨w, hw, hwy⟩ := hyS
  obtain ⟨z, hz, hwz⟩ := hw
  have hzcell : c s z ∈ cell R s.val := by
    rw [← hunit s]
    refine ⟨z, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hz ⊢
    linarith [hρhalf s]
  have hycell : y ∈ χ '' cell R s.val := by
    rw [← hwy, ← hwz]
    exact ⟨c s z, hzcell, rfl⟩
  have htrace : y ∈ χ '' lowerTrace R s.val := by
    rw [← carrier_inter_top_cell R S L hSR hLS order he m hcut χ D hCell hDisj s]
    exact ⟨hyA, hycell⟩
  rw [show lowerTrace R s.val = c s '' sphere (0 : Euclidean4) 1 from (hsphere s).symm] at htrace
  obtain ⟨v, hv, hvy⟩ := htrace
  obtain ⟨u, hu, hvu⟩ := hv
  have hzu : z = u := by
    have hcsz : c s z ∈ χ.source := hCell s.val s.property.1 hzcell
    have hcsu : c s u ∈ χ.source := by
      apply hCell s.val s.property.1
      rw [← hunit s]
      exact ⟨u, sphere_subset_closedBall hu, rfl⟩
    have h1 : χ (c s z) = y := by rw [hwz, hwy]
    have h2 : χ (c s u) = y := by rw [hvu, hvy]
    have hχeq : χ (c s z) = χ (c s u) := h1.trans h2.symm
    have hcu : c s z = c s u := χ.injOn hcsz hcsu hχeq
    exact (c s).injOn (by rw [hsrc s]; exact Set.mem_univ z)
      (by rw [hsrc s]; exact Set.mem_univ u) hcu
  have hnorm_u : ‖u‖ = 1 := by
    have := hu
    rwa [mem_sphere, dist_zero_right] at this
  have hnorm_z : ‖z‖ ≤ ρ s := by
    rw [mem_closedBall, dist_zero_right] at hz
    exact hz
  rw [hzu, hnorm_u] at hnorm_z
  linarith [hρhalf s]

/-- Distinct selected top faces have disjoint chart images. -/
theorem top_cells_disjoint
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces)
    (χ : OpenPartialHomeomorph Euclidean4 M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    {s s' : TopFaces S L} (hne : s ≠ s') :
    Disjoint (χ '' cell R s.val) (χ '' cell R s'.val) := by
  classical
  have hsR : s.val ∈ R.faces := hSR s.property.1
  have hs'R : s'.val ∈ R.faces := hSR s'.property.1
  have hnts : ¬ s.val ⊆ s'.val := by
    intro hsub
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
      rw [s'.property.2.2, s.property.2.2])))
  have hns't : ¬ s'.val ⊆ s.val := by
    intro hsub
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by
      rw [s.property.2.2, s'.property.2.2])).symm)
  have hcell : Disjoint (cell R s.val) (cell R s'.val) :=
    disjoint_derivedNeighborhoodCell_space R hsR hs'R hnts hns't
  rw [Set.disjoint_left]
  rintro y ⟨a, ha, rfl⟩ ⟨b, hb, hby⟩
  have hasrc : a ∈ χ.source := hCell s.val s.property.1 ha
  have hbsrc : b ∈ χ.source := hCell s'.val s'.property.1 hb
  have hba : b = a := χ.injOn hbsrc hasrc hby
  exact (Set.disjoint_left.mp hcell) ha (hba.symm ▸ hb)

/-- The selected top faces together with the low prefix are all of `S.faces`. -/
theorem faces_decomp
    (S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (hcard : ∀ i : Fin n, (order i).val.card ≤ 5)
    (m : ℕ)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4) :
    S.faces = previousFaces S L order m ∪ TopFaces S L := by
  classical
  have hinner : ∀ t ∈ S.faces, t ∉ L.faces →
      ((∃ j : Fin n, j.val < m ∧ (order j).val = t) ∨
        (t ∈ S.faces ∧ t ∉ L.faces ∧ t.card = 5)) := by
    intro t htS htL
    let a : ↥(S.faces \ L.faces) := ⟨t, htS, htL⟩
    have hja : (order (order.symm a)).val = t := congrArg Subtype.val (order.apply_symm_apply a)
    by_cases hj : (order.symm a).val < m
    · exact Or.inl ⟨order.symm a, hj, hja⟩
    · refine Or.inr ⟨htS, htL, ?_⟩
      have hnotlow : ¬ (order (order.symm a)).val.card ≤ 4 := by
        intro hc
        exact hj ((hcut (order.symm a)).mpr hc)
      have hle := hcard (order.symm a)
      rw [hja] at hnotlow hle
      omega
  ext t
  constructor
  · intro htS
    by_cases htL : t ∈ L.faces
    · exact Or.inl (Or.inl htL)
    · rcases hinner t htS htL with ⟨j, hj, hje⟩ | ⟨htS', htL', hc⟩
      · exact Or.inl (Or.inr ⟨j, hj, hje⟩)
      · exact Or.inr ⟨htS', htL', hc⟩
  · rintro (ht | ⟨htS, -, -⟩)
    · exact previousFaces_subset S L order hLS m ht
    · exact htS


/-- Any original subset of the selected whole cells is covered, after deleting the
closed holes, by the low-prefix carrier together with the shells. -/
theorem coverage
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (_hSR : S.faces ⊆ R.faces) (_hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (_he : Monotone fun j => (order j).val.card)
    (hcard : ∀ i : Fin n, (order i).val.card ≤ 5)
    (m : ℕ) (_hm : m ≤ n)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (_hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (_hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (_hsrc : ∀ s, (c s).source = univ)
    (_hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (_hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (_hρ : ∀ s, 0 < ρ s) (_hρhalf : ∀ s, ρ s < 1/2)
    {C : Set Euclidean4} (hC : C ⊆ ⋃ t ∈ S.faces, cell R t) :
    (χ '' C) \ (⋃ s : TopFaces S L, χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))) ⊆
      manifoldCarrier R S L order χ D m ∪
        ⋃ s : TopFaces S L,
          ((χ '' cell R s.val) \ (χ '' (c s '' ball (0 : Euclidean4) (ρ s)))) := by
  classical
  rintro y ⟨⟨x, hxC, rfl⟩, hyclosed⟩
  obtain ⟨t, htS, hxt⟩ := Set.mem_iUnion₂.mp (hC hxC)
  by_cases htprev : t ∈ previousFaces S L order m
  · refine Or.inl ?_
    rw [manifoldCarrier]
    exact Or.inr ⟨x, Set.mem_iUnion₂.mpr ⟨t, htprev, hxt⟩, rfl⟩
  · have htL : t ∉ L.faces := fun h => htprev (Or.inl h)
    have ht5 : t.card = 5 := by
      let a : ↥(S.faces \ L.faces) := ⟨t, htS, htL⟩
      have hja : (order (order.symm a)).val = t :=
        congrArg Subtype.val (order.apply_symm_apply a)
      have hnotlow : ¬ (order.symm a).val < m := by
        intro hlt
        exact htprev (Or.inr ⟨order.symm a, hlt, hja⟩)
      have h4 : ¬ (order (order.symm a)).val.card ≤ 4 :=
        fun hc => hnotlow ((hcut (order.symm a)).mpr hc)
      have h5le := hcard (order.symm a)
      rw [hja] at h4 h5le
      omega
    let s : TopFaces S L := ⟨t, htS, htL, ht5⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨s, ⟨⟨x, hxt, rfl⟩, ?_⟩⟩)
    intro hh
    obtain ⟨w, hw, hxw⟩ := hh
    obtain ⟨z, hz, hwz⟩ := hw
    exact hyclosed (Set.mem_iUnion.mpr ⟨s, ⟨c s z, ⟨z, ball_subset_closedBall hz, rfl⟩,
      by rw [hwz, hxw]⟩⟩)



/-- The exact actual last carrier splits into its low prefix and the selected
whole top cells, with the original order and cutoff. -/
theorem carrier_eq_low_union_top
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (hcard : ∀ i : Fin n, (order i).val.card ≤ 5)
    (m : ℕ) (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M) :
    manifoldCarrier R S L order χ D n =
      manifoldCarrier R S L order χ D m ∪ ⋃ s : TopFaces S L, χ '' cell R s.val := by
  rw [manifoldCarrier_last R S L order χ D hLS]
  ext y
  constructor
  · rintro (hyD | ⟨x,hx,rfl⟩)
    · exact Or.inl (Or.inl hyD)
    · obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp hx
      rw [faces_decomp S L hLS order hcard m hcut] at ht
      rcases ht with hprev | htop
      · exact Or.inl (Or.inr ⟨x,Set.mem_iUnion₂.mpr ⟨t,hprev,hxt⟩,rfl⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t,htop⟩,x,hxt,rfl⟩)
  · rintro (hy | hy)
    · rcases hy with hyD | ⟨x,hx,hxy⟩
      · exact Or.inl hyD
      · obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp hx
        exact Or.inr ⟨x,Set.mem_iUnion₂.mpr
          ⟨t,previousFaces_subset S L order hLS m ht,hxt⟩,hxy⟩
    · obtain ⟨s,x,hx,hxy⟩ := Set.mem_iUnion.mp hy
      exact Or.inr ⟨x,Set.mem_iUnion₂.mpr ⟨s.val,s.property.1,hx⟩,hxy⟩

/-- Removing all actual open holes from the original final carrier gives
exactly the low carrier and all original shells. -/
theorem perforated_carrier_eq
    {M : Type*} [TopologicalSpace M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (hcard : ∀ i : Fin n, (order i).val.card ≤ 5)
    (m : ℕ) (hm : m ≤ n)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (hsrc : ∀ s, (c s).source = univ)
    (hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (hρ : ∀ s, 0 < ρ s) (hρhalf : ∀ s, ρ s < 1/2) :
    (manifoldCarrier R S L order χ D m ∪
        ⋃ s : TopFaces S L, (χ '' cell R s.val) \ χ '' (c s '' ball 0 (ρ s))) =
      manifoldCarrier R S L order χ D n \
        (⋃ s : TopFaces S L, χ '' (c s '' ball 0 (ρ s))) := by
  classical
  have hopenclosed (s : TopFaces S L) : χ '' (c s '' ball 0 (ρ s)) ⊆
      χ '' (c s '' closedBall 0 (ρ s)) := image_mono (image_mono ball_subset_closedBall)
  have hopenCell (s : TopFaces S L) : χ '' (c s '' ball 0 (ρ s)) ⊆
      χ '' cell R s.val := by
    apply image_mono
    rw [← hunit s]
    exact image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hρhalf s])))
  have hlow := carrier_disjoint_closedHole R S L hSR hLS order he m hcut χ D hCell
    hDisj c hsrc hunit hsphere ρ hρ hρhalf
  have hdecomp := carrier_eq_low_union_top R S L hLS order hcard m hcut χ D
  ext y
  constructor
  · rintro (hyA | hyS)
    · refine ⟨manifoldCarrier_mono R S L order χ D hm hyA, ?_⟩
      intro hyhole
      obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hyhole
      exact Set.disjoint_left.mp hlow hyA (Set.mem_iUnion.mpr ⟨s,hopenclosed s hs⟩)
    · obtain ⟨s,hycell,hyhole⟩ := Set.mem_iUnion.mp hyS
      refine ⟨?_,?_⟩
      · rw [hdecomp]
        exact Or.inr (Set.mem_iUnion.mpr ⟨s,hycell⟩)
      · intro hyholes
        obtain ⟨s',hs'⟩ := Set.mem_iUnion.mp hyholes
        by_cases heq : s = s'
        · subst s'
          exact hyhole hs'
        · exact Set.disjoint_left.mp (top_cells_disjoint R S L hSR χ hCell heq)
            hycell (hopenCell s' hs')
  · rintro ⟨hyfinal,hyholes⟩
    rw [hdecomp] at hyfinal
    rcases hyfinal with hylow | hytop
    · exact Or.inl hylow
    · obtain ⟨s,hys⟩ := Set.mem_iUnion.mp hytop
      exact Or.inr (Set.mem_iUnion.mpr ⟨s,hys,
        fun hh => hyholes (Set.mem_iUnion.mpr ⟨s,hh⟩)⟩)

/-- The original DS057 seven-conclusion contract, with no replacement of
its charts, carriers, radii or original old region. -/
theorem original_perforated_carrier :
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (_hSR : S.faces ⊆ R.faces) (_hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (_he : Monotone fun j => (order j).val.card)
    (_hcard : ∀ i : Fin n, (order i).val.card ≤ 5)
    (m : ℕ) (_hm : m ≤ n)
    (_hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (_hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (_hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (_hsrc : ∀ s, (c s).source = univ)
    (_hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (_hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (_hρ : ∀ s, 0 < ρ s) (_hρhalf : ∀ s, ρ s < 1/2),
    let hole : TopFaces S L → Set M := fun s => χ '' (c s '' ball (0 : Euclidean4) (ρ s))
    let closedHole : TopFaces S L → Set M := fun s => χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))
    let shell : TopFaces S L → Set M := fun s => (χ '' cell R s.val) \ hole s
    let A : ℕ → Set M := manifoldCarrier R S L order χ D
    (∀ s : TopFaces S L, A m ∩ (χ '' cell R s.val) = χ '' lowerTrace R s.val) ∧
    Disjoint (A m) (⋃ s, closedHole s) ∧
    (A m ∪ ⋃ s, shell s) = A n \ (⋃ s, hole s) ∧
    Disjoint D (⋃ s, closedHole s) ∧
    (D \ (⋃ s, hole s)) = D ∧
    (∀ s, shell s = χ '' (c s '' (closedBall (0 : Euclidean4) 1 \ ball (0 : Euclidean4) (ρ s)))) ∧
    (∀ C : Set Euclidean4, C ⊆ ⋃ t ∈ S.faces, cell R t →
      (χ '' C) \ (⋃ s, closedHole s) ⊆ A m ∪ ⋃ s, shell s)
 := by
  intro M _ _ R S L _ hSR hLS n order he hcard m hm hcut χ D hCell hDisj
    c hsrc hunit hsphere ρ hρ hρhalf
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact carrier_inter_top_cell R S L hSR hLS order he m hcut χ D hCell hDisj
  · exact carrier_disjoint_closedHole R S L hSR hLS order he m hcut χ D hCell hDisj
      c hsrc hunit hsphere ρ hρ hρhalf
  · exact perforated_carrier_eq R S L hSR hLS order he hcard m hm hcut χ D hCell hDisj
      c hsrc hunit hsphere ρ hρ hρhalf
  · exact original_disjoint_closedHole R S L hSR hLS order he χ D hCell hDisj
      c hsrc hunit hsphere ρ hρ hρhalf
  · exact original_sdiff_holes R S L hSR hLS order he χ D hCell hDisj
      c hsrc hunit hsphere ρ hρ hρhalf
  · exact shell_eq R S L χ hCell c hsrc hunit ρ hρhalf
  · intro C hC
    exact coverage R S L hSR hLS order he hcard m hm hcut χ D hCell hDisj
      c hsrc hunit hsphere ρ hρ hρhalf hC

#print axioms shell_eq
#print axioms carrier_disjoint_closedHole
#print axioms top_cells_disjoint
#print axioms faces_decomp
#print axioms coverage
#print axioms carrier_eq_low_union_top
#print axioms perforated_carrier_eq
#print axioms original_perforated_carrier
#check original_perforated_carrier
end DS057OriginalPerforatedCarrier
