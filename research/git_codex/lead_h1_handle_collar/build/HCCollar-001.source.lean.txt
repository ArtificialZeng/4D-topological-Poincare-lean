import HCUniform
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
/-! Compact-level collar germs. This record omits the batch, O, G, and every
compact-neighbourhood field of CollarData. Its existence is an OPEN analytic input. -/
structure HCLevelCollars {X : Set (W U)} (N : NeatFrontier U X)
    (R : Set (W U)) (ε : ℝ) where
  fflow : W U × ℝ → W U
  fflow_smooth : ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ fflow
    (R ×ˢ Ioo (-ε) ε)
  fflow_zero : ∀ w ∈ R, fflow (w, 0) = w
  fflow_level : ∀ w ∈ R, ∀ s ∈ Ioo (-ε) ε, N.ρ (fflow (w, s)) = N.ρ w + s
  fflow_strata : ∀ w ∈ R, ∀ s ∈ Ioo (-ε) ε, ∀ e : Side,
    (fflow (w, s) ∈ sideSet U e ↔ w ∈ sideSet U e)
  bflow : P × ℝ → W U
  bflow_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ bflow
    ({p | bottom (U : Set P) p ∈ R} ×ˢ Ico 0 ε)
  bflow_zero : ∀ p, bottom (U : Set P) p ∈ R → bflow (p, 0) = bottom (U : Set P) p
  bflow_level : ∀ p, bottom (U : Set P) p ∈ R →
    ∀ t ∈ Ico 0 ε, N.ρ (bflow (p, t)) = N.ρ (bottom (U : Set P) p)
  bflow_off : ∀ p, bottom (U : Set P) p ∈ R →
    ∀ t ∈ Ioo 0 ε, bflow (p, t) ∈ interiorStratum U
  bflow_inj : InjOn bflow
    ({p | bottom (U : Set P) p ∈ R} ×ˢ Ico 0 ε)
  tflow : U × ℝ → W U
  tflow_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ tflow
    ({u | top (U : Set P) u ∈ R} ×ˢ Ico 0 ε)
  tflow_zero : ∀ u, top (U : Set P) u ∈ R → tflow (u, 0) = top (U : Set P) u
  tflow_level : ∀ u, top (U : Set P) u ∈ R →
    ∀ t ∈ Ico 0 ε, N.ρ (tflow (u, t)) = N.ρ (top (U : Set P) u)
  tflow_off : ∀ u, top (U : Set P) u ∈ R →
    ∀ t ∈ Ioo 0 ε, tflow (u, t) ∈ interiorStratum U
  tflow_inj : InjOn tflow
    ({u | top (U : Set P) u ∈ R} ×ˢ Ico 0 ε)

variable (U) in
/-- OPEN: smooth compatible collars near each compact subset of the neat level. -/
def hcCompactLevelCollarsTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (K : Set (W U)),
    IsCompact K → K ⊆ {w | N.ρ w = N.c} →
    ∃ R : Set (W U), IsOpen R ∧ K ⊆ R ∧
      ∃ η : ℝ, 0 < η ∧ Nonempty (HCLevelCollars N R η)

/-- Extend the germ maps outside R and shrink their time interval. No smoothness
outside the frozen CollarData domains is asserted or needed. -/
def hcCollarData_of_germ {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O G R : Set (W U)} {ε η : ℝ}
    (hG : IsOpen G) (hcG : IsCompact (closure G)) (hSG : ∀ i, (S i).disk ⊆ G)
    (hGO : G ⊆ O) (hε : 0 < ε) (hεη : ε ≤ η)
    (hband : ∀ w ∈ G, |N.ρ w - N.c| < ε → w ∈ R)
    (C : HCLevelCollars N R η) : CollarData X N S O := by
  classical
  have htime : Ioo (-ε) ε ⊆ Ioo (-η) η := fun _ hs =>
    ⟨lt_of_le_of_lt (neg_le_neg hεη) hs.1, lt_of_lt_of_le hs.2 hεη⟩
  have hbtime : Ico 0 ε ⊆ Ico 0 η := fun _ ht =>
    ⟨ht.1, lt_of_lt_of_le ht.2 hεη⟩
  have hotime : Ioo 0 ε ⊆ Ioo 0 η := fun _ ht =>
    ⟨ht.1, lt_of_lt_of_le ht.2 hεη⟩
  have hfsub : ({w | w ∈ G ∧ |N.ρ w - N.c| < ε} ×ˢ Ioo (-ε) ε) ⊆
      R ×ˢ Ioo (-η) η := fun _ h => ⟨hband _ h.1.1 h.1.2, htime h.2⟩
  have hbsub : ({p | bottom (U : Set P) p ∈ G ∧
      |N.ρ (bottom (U : Set P) p) - N.c| < ε} ×ˢ Ico 0 ε) ⊆
      {p | bottom (U : Set P) p ∈ R} ×ˢ Ico 0 η :=
    fun _ h => ⟨hband _ h.1.1 h.1.2, hbtime h.2⟩
  have htsub : ({u | top (U : Set P) u ∈ G ∧
      |N.ρ (top (U : Set P) u) - N.c| < ε} ×ˢ Ico 0 ε) ⊆
      {u | top (U : Set P) u ∈ R} ×ˢ Ico 0 η :=
    fun _ h => ⟨hband _ h.1.1 h.1.2, hbtime h.2⟩
  refine {
    G := G, isOpen := hG, compact_closure := hcG, cores := hSG, sub := hGO
    ε := ε, ε_pos := hε
    fflow := fun q => if q.1 ∈ R then C.fflow q else q.1
    bflow := fun q => if bottom (U : Set P) q.1 ∈ R then C.bflow q
      else bottom (U : Set P) q.1
    tflow := fun q => if top (U : Set P) q.1 ∈ R then C.tflow q
      else top (U : Set P) q.1
    fflow_smooth := ?_, fflow_zero := ?_, fflow_level := ?_, fflow_strata := ?_
    bflow_smooth := ?_, bflow_zero := ?_, bflow_level := ?_, bflow_off := ?_, bflow_inj := ?_
    tflow_smooth := ?_, tflow_zero := ?_, tflow_level := ?_, tflow_off := ?_, tflow_inj := ?_ }
  · apply (C.fflow_smooth.mono hfsub).congr
    rintro ⟨w,s⟩ ⟨⟨hw,hb⟩,hs⟩
    simp only [ite_eq_left (hband w hw hb)]
  · intro w hw
    by_cases h : w ∈ R
    · simpa only [ite_eq_left h] using C.fflow_zero w h
    · simp only [ite_eq_right h]
  · intro w hw hb s hs
    simpa only [ite_eq_left (hband w hw hb)] using C.fflow_level w (hband w hw hb) s (htime hs)
  · intro w hw hb s hs e
    simpa only [ite_eq_left (hband w hw hb)] using C.fflow_strata w (hband w hw hb) s (htime hs) e
  · apply (C.bflow_smooth.mono hbsub).congr
    rintro ⟨p,t⟩ ⟨⟨hp,hb⟩,ht⟩
    simp only [ite_eq_left (hband _ hp hb)]
  · intro p
    by_cases h : bottom (U : Set P) p ∈ R
    · simpa only [ite_eq_left h] using C.bflow_zero p h
    · simp only [ite_eq_right h]
  · intro p hp hb t ht
    simpa only [ite_eq_left (hband _ hp hb)] using C.bflow_level p (hband _ hp hb) t (hbtime ht)
  · intro p hp hb t ht
    simpa only [ite_eq_left (hband _ hp hb)] using C.bflow_off p (hband _ hp hb) t (hotime ht)
  · intro x hx y hy heq
    apply C.bflow_inj (hbsub hx) (hbsub hy)
    simpa only [ite_eq_left (hband _ hx.1.1 hx.1.2), ite_eq_left (hband _ hy.1.1 hy.1.2)] using heq
  · apply (C.tflow_smooth.mono htsub).congr
    rintro ⟨u,t⟩ ⟨⟨hu,hb⟩,ht⟩
    simp only [ite_eq_left (hband _ hu hb)]
  · intro u
    by_cases h : top (U : Set P) u ∈ R
    · simpa only [ite_eq_left h] using C.tflow_zero u h
    · simp only [ite_eq_right h]
  · intro u hu hb t ht
    simpa only [ite_eq_left (hband _ hu hb)] using C.tflow_level u (hband _ hu hb) t (hbtime ht)
  · intro u hu hb t ht
    simpa only [ite_eq_left (hband _ hu hb)] using C.tflow_off u (hband _ hu hb) t (hotime ht)
  · intro x hx y hy heq
    apply C.tflow_inj (htsub hx) (htsub hy)
    simpa only [ite_eq_left (hband _ hx.1.1 hx.1.2), ite_eq_left (hband _ hy.1.1 hy.1.2)] using heq

/-- CONDITIONAL HA0a: the only remaining input is the compact-level analytic germ supplier. -/
theorem handleCollarTarget_holds_of_compactLevelCollars
    (hlocal : hcCompactLevelCollarsTarget U) : handleCollarTarget U := by
  intro X N j S _hdisj O hO hSO
  obtain ⟨G, hG, hcG, hSG, hGO⟩ := hc_compact_neighbourhood S hO hSO
  let K := closure G ∩ {w | N.ρ w = N.c}
  have hK : IsCompact K := hcG.inter_right
    (isClosed_eq N.smooth.continuous continuous_const)
  obtain ⟨R, hR, hKR, η, hη, ⟨C⟩⟩ := hlocal X N K hK inter_subset_right
  obtain ⟨δ, hδ, hδR⟩ := hc_compact_level_band hcG hR N.smooth.continuous hKR
  let ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  exact ⟨hcCollarData_of_germ hG hcG hSG ((subset_closure).trans hGO) hε
    (min_le_right δ η) (fun w hw hb => hδR w (subset_closure hw)
      (lt_of_lt_of_le hb (min_le_left δ η))) C⟩

end Poincare4D.H1.Handle
