import H1I3PreparedTipPair

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3C
open I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Boxes for the actual prepared tips can be chosen in the complement of
a closed obstacle while all lower and upper comparison tracks retain their
original strict-band and side control. -/
theorem prepare_original_tip_pair_away
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    (s : Side) {p q : W U} (hpq : p ≠ q) (L A : Path p q)
    (hL : ∀ t, L t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b)
    (hI : ∀ t, t ≠ 0 → t ≠ 1 → L t ∈ interiorStratum U)
    (hA : ∀ t, A t ∈ sideSet U s ∩ H1.band R m b)
    {Z : Set (W U)} (hZ : IsClosed Z) (hpZ : p ∉ Z) (hqZ : q ∉ Z) :
    ∃ T : PreparedTipPair R m b N s L A,
      T.leftSupport ⊆ Zᶜ ∧ T.rightSupport ⊆ Zᶜ := by
  let G : Set (W U) := {w | N.c < N.ρ w} ∩ H1.band R m b
  have hG : IsOpen G := (isOpen_lt continuous_const N.smooth.continuous).inter (original_band_open R m b)
  have hpG : p ∈ G := L.source ▸ hL 0
  have hqG : q ∈ G := L.target ▸ hL 1
  have hpS : p ∈ sideSet U s := A.source ▸ (hA 0).1
  have hqS : q ∈ sideSet U s := A.target ▸ (hA 1).1
  obtain ⟨B₀,B₁,hB₀,hB₁,hpB,hqB,hD⟩ := t2_separation hpq
  let G₀ := G ∩ (B₀ ∩ Zᶜ)
  let G₁ := G ∩ (B₁ ∩ Zᶜ)
  obtain ⟨C₀⟩ := native_tip_box_exists s hpS (hG.inter (hB₀.inter hZ.isOpen_compl)) (show p ∈ G₀ from ⟨hpG,hpB,hpZ⟩)
  obtain ⟨C₁⟩ := native_tip_box_exists s hqS (hG.inter (hB₁.inter hZ.isOpen_compl)) (show q ∈ G₁ from ⟨hqG,hqB,hqZ⟩)
  obtain ⟨v₀,hv₀⟩ := exists_tip_tangent C₀
  obtain ⟨v₁,hv₁⟩ := exists_tip_tangent C₁
  obtain ⟨r,hr,hReadL⟩ :=
    endpoint_regions_read L C₀.open_region C₁.open_region C₀.tip_mem C₁.tip_mem
  obtain ⟨k,hk,hReadU⟩ :=
    endpoint_regions_read A C₀.open_region C₁.open_region C₀.tip_mem C₁.tip_mem
  let ε := min (1/16) (min (r/4) (k/4))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hshort : ε < 1/8 := (min_le_left _ _).trans_lt (by norm_num)
  have hεr : ε ≤ r/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεk : ε ≤ k/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨L',HL,hfixL,hmemL,hintL,hLower0,hLower1⟩ :=
    insert_both_tips C₀ C₁ hv₀ hv₁ true L hε hshort (fun t ht => hReadL t (by linarith)) hI
  obtain ⟨A',HA,hfixA,hmemA,hsideA,hUpper0,hUpper1⟩ :=
    insert_both_tips C₀ C₁ hv₀ hv₁ false A hε hshort (fun t ht => hReadU t (by linarith))
      (fun t => (hA t).1)
  have hstrict (z : I3DiskSource.Square) : HL z ∈ G := by
    rcases hmemL z.1 z.2 with h | h
    · exact h.symm ▸ hL z.2
    · rcases h with h | h
      · exact h.1
      · exact h.1
  have hOld (z : I3DiskSource.Square) : HL z ∈ X ∩ H1.band R m b := by
    have h := hstrict z
    have hρ : N.c < N.ρ (HL z) := h.1
    exact ⟨(Set.ext_iff.mp N.eq _).mpr hρ.le,h.2⟩
  have hUpper (z : I3DiskSource.Square) : HA z ∈ sideSet U s ∩ H1.band R m b := by
    refine ⟨hsideA z.1 z.2,?_⟩
    rcases hmemA z.1 z.2 with h | h
    · exact h.symm ▸ (hA z.2).2
    · rcases h with h | h
      · exact h.1.2
      · exact h.1.2
  let a : I := ⟨ε/2, (half_pos hε).le,by linarith⟩
  let d := unitInterval.symm a
  have ha : 0 < a := half_pos hε
  have hdread : (d:ℝ) = 1-ε/2 := rfl
  have hd : d < 1 := by change (d:ℝ) < 1; rw [hdread]; linarith
  have had : a < d := by change ε/2 < (d:ℝ); rw [hdread]; linarith
  have hLS (t : I) : L' t ∈ G := by
    have e : HL (1,t) = L' t := HL.apply_one t
    exact e ▸ hstrict (1,t)
  have hLI (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : L' t ∈ interiorStratum U := by
    have e : HL (1,t) = L' t := HL.apply_one t
    exact e ▸ hintL 1 t h0 h1
  obtain ⟨middle⟩ := native_middle_windows R m b N L' ha hd hLS hLI
  exact ⟨⟨G₀,G₁,hD.mono (fun _ h => h.2.1) (fun _ h => h.2.1),inter_subset_left,inter_subset_left,
    C₀,C₁,v₀,v₁,hv₀,hv₁,ε,hε,hshort,a,d,rfl,hdread,ha,had,hd,L',A',HL,HA,
    hfixL,hfixA,hOld,hstrict,hintL,hUpper,hLower0,hUpper0,hLower1,hUpper1,
    tipGerm_smooth C₀ hv₀ true,tipGerm_smooth C₁ hv₁ false,
    fun _ ht => tipGerm_regular C₀ hv₀ true ht,fun _ ht => tipGerm_regular C₁ hv₁ false ht,
    tipGerm_injective C₀ hv₀ true,tipGerm_injective C₁ hv₁ false,middle⟩,fun _ h => h.2.2,fun _ h => h.2.2⟩

end Poincare4D.H1.Handle.I3C
