import I5XSmoothCircleTrack
import I5XLevelCrossAtlas

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport IndexOnePartner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Impose an open control region on a compact read while retaining a
diagonal neighborhood at every point of the ambient space. -/
theorem restrict_compact_diagonal {M : Type} [TopologicalSpace M] [T2Space M]
    {K V : Set M} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    {A : Set (M × M)} (hA : IsOpen A) (hDiag : ∀ x, (x,x) ∈ A) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x,x) ∈ D) ∧
      ∀ x y, x ∈ K → (x,y) ∈ D → y ∈ V ∧ (x,y) ∈ A := by
  let D := A ∩ ((V ×ˢ V) ∪ (Kᶜ ×ˢ univ))
  refine ⟨D,hA.inter ((hV.prod hV).union (hK.isClosed.isOpen_compl.prod isOpen_univ)),?_,?_⟩
  · intro x
    refine ⟨hDiag x,?_⟩
    by_cases hx : x ∈ K
    · exact Or.inl ⟨hKV hx,hKV hx⟩
    · exact Or.inr ⟨hx,mem_univ _⟩
  · intro x y hx hy
    rcases hy.2 with h | h
    · exact ⟨h.2,hy.1⟩
    · exact (h.1 hx).elim

theorem band_homotopy_trans {X B : Set (W U)} {f g h : C(CollarCircle, frontier X)}
    (F : f.Homotopy g) (G : g.Homotopy h) (hF : ∀ z, (F z).val ∈ B)
    (hG : ∀ z, (G z).val ∈ B) :
    ∀ z, ((F.trans G) z).val ∈ B := by
  intro z
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hF _
  · exact hG _

private theorem lift_band_comparison {V : Set (I5CollarInterior U)} (hV : IsOpen V)
    {g : ℝ → I5CollarInterior U} (hgp : Periodic g 1) (hgc : Continuous g) (hgV : ∀ t, g t ∈ V)
    {A : Set (W U × W U)} (hA : IsOpen A) (hDiag : ∀ w, (w,w) ∈ A) :
    ∃ D : Set (I5CollarInterior U × I5CollarInterior U), IsOpen D ∧ (∀ x, (x,x) ∈ D) ∧
      ∀ t x, (g t,x) ∈ D → x ∈ V ∧ ((g t).val,x.val) ∈ A := by
  let L : I5CollarInterior U × I5CollarInterior U → W U × W U :=
    Prod.map Subtype.val Subtype.val
  have hL : Continuous L :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  obtain ⟨D,hD,hDd,hDuse⟩ := restrict_compact_diagonal
    (hgp.compact_of_continuous one_ne_zero hgc) hV (by rintro _ ⟨t,rfl⟩; exact hgV t)
    (hA.preimage hL) (fun x => hDiag x.val)
  exact ⟨D,hD,hDd,fun t x hx => hDuse _ _ (mem_range_self t) hx⟩

/-- One embedded replacement and its actual free homotopy, with an
arbitrary finite list of compact smooth periodic obstacles. -/
theorem embedded_circle_avoiding_with_track {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (f : C(CollarCircle,frontier X)) (hf : ∀ q, (f q).val ∈ B ∩ interiorStratum U)
    {k : ℕ} (others : Fin k → ℝ → I5CollarInterior U)
    (hOthers : ∀ j, ContMDiff 𝓘(ℝ) i5CollarInteriorModel ∞ (others j))
    (hPer : ∀ j, Periodic (others j) 1) :
    ∃ G : I5PeriodicEmbeddedRead N B,
      (∀ j, Disjoint (range G.read) (range (others j))) ∧
      ∃ H : f.Homotopy G.germ.frontierRead, ∀ z, (H z).val ∈ B := by
  obtain ⟨g,hgp,hgs,hgl,hgb,H₀,hH₀⟩ := smooth_circle_with_band_track N hB f hf
  let f₀ := nativeFrontierPeriodicRead N g hgp hgs hgl
  obtain ⟨A,hA,hAd,hTrack⟩ := frontier_circle_homotopy_control N hB f₀
    (periodicFrontierRead_interior_band N hgp hgs hgl hgb)
  let V := (Subtype.val : I5CollarInterior U → W U) ⁻¹' B
  have hV : IsOpen V := hB.preimage continuous_subtype_val
  obtain ⟨D,hD,hDd,hUse⟩ :=
    lift_band_comparison hV hgp hgs.continuous hgb hA hAd
  have hS := N.smooth.comp (i5CollarInterior_val_smooth (U := U))
  have hR := i5CollarInterior_level_regular N
  obtain ⟨a,has,hap,ha,hAway⟩ :=
    avoid_finite_periodic_level_curves hS hR hgs hgp hgl others hOthers hPer hD hDd
  have hal (t : ℝ) : N.ρ (a t).val = N.c := (ha t).1
  have hab (t : ℝ) : (a t).val ∈ B := (hUse t (a t) (ha t).2).1
  let f₁ := nativeFrontierPeriodicRead N a hap has hal
  obtain ⟨H₁,hH₁⟩ := hTrack f₁ (by
    intro q
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
    change ((f₀ (t : CollarCircle)).val,(f₁ (t : CollarCircle)).val) ∈ A
    rw [show (f₀ (t : CollarCircle)).val = (g t).val from nativeFrontierPeriodicRead_coe _ _ _ _ _,
      show (f₁ (t : CollarCircle)).val = (a t).val from nativeFrontierPeriodicRead_coe _ _ _ _ _]
    exact (hUse t (a t) (ha t).2).2)
  let Z := ⋃ j, range (others j)
  have hZ : IsCompact Z := isCompact_iUnion (fun j =>
    (hPer j).compact_of_continuous one_ne_zero (hOthers j).continuous)
  have haV (t : ℝ) : a t ∈ V \ Z := by
    refine ⟨hab t,?_⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hAway j) (mem_range_self t) hj
  obtain ⟨A',hA',hA'd,hTrack'⟩ := frontier_circle_homotopy_control N hB f₁
    (periodicFrontierRead_interior_band N hap has hal hab)
  obtain ⟨D',hD',hD'd,hUse'⟩ :=
    lift_band_comparison (hV.sdiff hZ.isClosed) hap has.continuous haV hA' hA'd
  obtain ⟨b,hbs,hbp,hb,hEmb⟩ := embed_near_periodic_level hS hR has hap hal hD' hD'd
  let G : I5PeriodicEmbeddedRead N B :=
    ⟨b,hbs,hbp,fun t => (hb t).1,fun t => (hUse' t _ (hb t).2).1.1,hEmb⟩
  have hDis (j : Fin k) : Disjoint (range G.read) (range (others j)) := by
    apply disjoint_left.mpr
    rintro _ ⟨t,rfl⟩ hu
    exact (hUse' t _ (hb t).2).1.2 (mem_iUnion.mpr ⟨j,hu⟩)
  obtain ⟨H₂,hH₂⟩ := hTrack' G.germ.frontierRead (by
    intro q
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective q
    change ((f₁ (t : CollarCircle)).val,(G.germ.frontierRead (t : CollarCircle)).val) ∈ A'
    rw [show (f₁ (t : CollarCircle)).val = (a t).val from nativeFrontierPeriodicRead_coe _ _ _ _ _,
      G.germ_coe]
    exact (hUse' t _ (hb t).2).2)
  exact ⟨G,hDis,(H₀.trans H₁).trans H₂,
    band_homotopy_trans _ _ (band_homotopy_trans _ _ hH₀ hH₁) hH₂⟩

end Poincare4D.H1.Handle.I5X
