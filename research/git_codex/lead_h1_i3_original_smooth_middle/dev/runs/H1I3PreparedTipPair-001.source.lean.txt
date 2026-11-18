import H1I3PairedTipInsertion

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

structure PreparedTipPair (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) (s : Side) {p q : W U} (L A : Path p q) where
  leftSupport : Set (W U)
  rightSupport : Set (W U)
  supports_disjoint : Disjoint leftSupport rightSupport
  left_strict : leftSupport ⊆ {w | N.c < N.ρ w} ∩ H1.band R m b
  right_strict : rightSupport ⊆ {w | N.c < N.ρ w} ∩ H1.band R m b
  leftBox : NativeTipBox U s p leftSupport
  rightBox : NativeTipBox U s q rightSupport
  leftTangent : Euclidean4
  rightTangent : Euclidean4
  left_norm : ‖leftTangent‖ = leftBox.radius/2
  right_norm : ‖rightTangent‖ = rightBox.radius/2
  ε : ℝ
  ε_pos : 0 < ε
  ε_small : ε < 1/8
  a : I
  d : I
  a_exact : (a:ℝ) = ε/2
  d_exact : (d:ℝ) = 1-ε/2
  a_pos : 0 < a
  a_lt_d : a < d
  d_lt_one : d < 1
  lower : Path p q
  upper : Path p q
  lowerHom : L.Homotopy lower
  upperHom : A.Homotopy upper
  lower_fixed : ∀ u (t : I), 2*ε ≤ (t:ℝ) → (t:ℝ) ≤ 1-2*ε → lowerHom (u,t) = L t
  upper_fixed : ∀ u (t : I), 2*ε ≤ (t:ℝ) → (t:ℝ) ≤ 1-2*ε → upperHom (u,t) = A t
  lower_old : ∀ z, lowerHom z ∈ X ∩ H1.band R m b
  lower_strict : ∀ z, lowerHom z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b
  lower_interior : ∀ (u t : I), t ≠ 0 → t ≠ 1 → lowerHom (u,t) ∈ interiorStratum U
  upper_side : ∀ z, upperHom z ∈ sideSet U s ∩ H1.band R m b
  left_lower : ∀ t : I, (t:ℝ) ≤ ε →
    lower t = tipGerm leftBox leftTangent true (insertedTipTime true true ε t)
  left_upper : ∀ t : I, (t:ℝ) ≤ ε →
    upper t = tipGerm leftBox leftTangent true (insertedTipTime true false ε t)
  right_lower : ∀ t : I, (t:ℝ) ≤ ε →
    lower.symm t = tipGerm rightBox rightTangent false (insertedTipTime false true ε t)
  right_upper : ∀ t : I, (t:ℝ) ≤ ε →
    upper.symm t = tipGerm rightBox rightTangent false (insertedTipTime false false ε t)
  left_smooth : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (tipGerm leftBox leftTangent true) (Ioo (-2) 2)
  right_smooth : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (tipGerm rightBox rightTangent false) (Ioo (-2) 2)
  left_regular : ∀ t ∈ Ioo (-2) 2, mfderiv 𝓘(ℝ) nativeModel (tipGerm leftBox leftTangent true) t 1 ≠ 0
  right_regular : ∀ t ∈ Ioo (-2) 2, mfderiv 𝓘(ℝ) nativeModel (tipGerm rightBox rightTangent false) t 1 ≠ 0
  left_inj : InjOn (tipGerm leftBox leftTangent true) (Ioo (-2) 2)
  right_inj : InjOn (tipGerm rightBox rightTangent false) (Ioo (-2) 2)
  middle : MiddleWindows lower.toContinuousMap (strictMiddleRegion R m b N) (Icc a d)

theorem prepare_original_tip_pair
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    (s : Side) {p q : W U} (hpq : p ≠ q) (L A : Path p q)
    (hL : ∀ t, L t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b)
    (hI : ∀ t, t ≠ 0 → t ≠ 1 → L t ∈ interiorStratum U)
    (hA : ∀ t, A t ∈ sideSet U s ∩ H1.band R m b) :
    Nonempty (PreparedTipPair R m b N s L A) := by
  let G : Set (W U) := {w | N.c < N.ρ w} ∩ H1.band R m b
  have hG : IsOpen G := (isOpen_lt continuous_const N.smooth.continuous).inter (original_band_open R m b)
  have hpG : p ∈ G := L.source ▸ hL 0
  have hqG : q ∈ G := L.target ▸ hL 1
  have hpS : p ∈ sideSet U s := A.source ▸ (hA 0).1
  have hqS : q ∈ sideSet U s := A.target ▸ (hA 1).1
  obtain ⟨B₀,B₁,hB₀,hB₁,hpB,hqB,hD⟩ := t2_separation hpq
  let G₀ := G ∩ B₀
  let G₁ := G ∩ B₁
  obtain ⟨C₀⟩ := native_tip_box_exists s hpS (hG.inter hB₀) (show p ∈ G₀ from ⟨hpG,hpB⟩)
  obtain ⟨C₁⟩ := native_tip_box_exists s hqS (hG.inter hB₁) (show q ∈ G₁ from ⟨hqG,hqB⟩)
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
  exact ⟨⟨G₀,G₁,hD.mono inter_subset_right inter_subset_right,inter_subset_left,inter_subset_left,
    C₀,C₁,v₀,v₁,hv₀,hv₁,ε,hε,hshort,a,d,rfl,hdread,ha,had,hd,L',A',HL,HA,
    hfixL,hfixA,hOld,hstrict,hintL,hUpper,hLower0,hUpper0,hLower1,hUpper1,
    tipGerm_smooth C₀ hv₀ true,tipGerm_smooth C₁ hv₁ false,
    fun _ ht => tipGerm_regular C₀ hv₀ true ht,fun _ ht => tipGerm_regular C₁ hv₁ false ht,
    tipGerm_injective C₀ hv₀ true,tipGerm_injective C₁ hv₁ false,middle⟩⟩

/-- The prepared read is smooth on an open neighborhood of the compact
positive overlap [ε/2, 3ε/4]. This works for either read at either tip. -/
theorem inserted_tip_smooth_overlap {s : Side} {p q : W U} {G : Set (W U)}
    (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first lower : Bool) (B : Path p q) {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1/8)
    (hread : ∀ t : I, (t:ℝ) ≤ ε →
      B t = tipGerm C v first (insertedTipTime first lower ε t)) :
    ContMDiffOn 𝓘(ℝ) nativeModel ∞ B.extend (Ioo 0 ε) := by
  let f : ℝ → ℝ := fun t => tipSigned first (tipSigned lower (t/(2*ε)))
  have hfs : ContDiff ℝ ∞ f := (tipSigned_smooth first).comp
    ((tipSigned_smooth lower).comp (contDiff_id.div_const _))
  have htI (t : ℝ) (ht : t ∈ Ioo 0 ε) : t ∈ (unitInterval : Set ℝ) :=
    ⟨ht.1.le,by linarith [ht.2]⟩
  have hmap : MapsTo f (Ioo 0 ε) (Ioo (-2) 2) := by
    intro t ht
    exact abs_lt.mp (insertedTipTime_small (t := ⟨t,htI t ht⟩) hε (by linarith [ht.2]) first lower)
  apply ((tipGerm_smooth C hv first).comp hfs.contMDiff.contMDiffOn hmap).congr
  intro t ht
  exact (B.extend_apply (htI t ht)).trans (hread ⟨t,htI t ht⟩ ht.2.le)

end Poincare4D.H1.Handle.I3SmoothMiddle
