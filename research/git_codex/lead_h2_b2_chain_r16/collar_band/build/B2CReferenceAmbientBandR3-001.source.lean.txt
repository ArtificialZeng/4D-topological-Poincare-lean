import B2CAmbientPairBandR3
import B2CFiniteWindowR3

noncomputable section
set_option autoImplicit false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open ActualNativeCriticalValueShift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- A once-for-the-input source of ambient windows when the physical ends
are outside the active band. The condition on exterior critical points is
on the reference height, which all frozen states keep there. -/
structure B2CReferenceAmbientBand (A : AdmissibleInputR3 D) : Prop where
  compact_band : IsCompact (D.base ⁻¹' Icc A.δ (1-A.δ))
  exterior_regular : ∀ x ∉ Z.carrier, D.base x ∈ Icc A.δ (1-A.δ) →
    ¬ IsCriticalPointAt nativeModel D.base x
  physical_marked : nativeModel.boundary (W U) ∩ Z.carrier ⊆ D.N
  physical_off_band : ∀ x ∈ nativeModel.boundary (W U), D.base x ∉ Icc A.δ (1-A.δ)

theorem state_reference_exterior_germ (S : MorseState D) {x : W U} (hx : x ∉ Z.carrier) :
    S.f =ᶠ[𝓝 x] D.base := by
  obtain ⟨K,hK,hEq⟩ := S.support
  refine eventuallyEq_of_mem (Z.compact.isClosed.isOpen_compl.mem_nhds hx) ?_
  exact fun y hy => hEq (fun h => hy (interior_subset (hK.2 h).1))

theorem ambient_pair_bands_of_reference {A : AdmissibleInputR3 D}
    (H : B2CReferenceAmbientBand A) : B2CAmbientPairBandSupply A := by
  intro S hinj p q hpq hadj
  let T := S.val
  have hCover (x : W U) (hx : T.f x ∈ Icc A.δ (1-A.δ)) :
      x ∈ Z.carrier ∪ D.base ⁻¹' Icc A.δ (1-A.δ) := by
    by_cases h : x ∈ Z.carrier
    · exact Or.inl h
    · right
      change D.base x ∈ Icc A.δ (1-A.δ)
      exact (state_reference_exterior_germ T h).eq_of_nhds ▸ hx
  have hc (x : W U) (hx : T.f x ∈ Icc A.δ (1-A.δ))
      (hm : IsCriticalPointAt nativeModel T.f x) : x ∈ Crit T := by
    refine ⟨?_,hm⟩
    by_contra h
    have he := state_reference_exterior_germ T h
    have hf : D.base x ∈ Icc A.δ (1-A.δ) := he.eq_of_nhds ▸ hx
    apply H.exterior_regular x h hf
    have hshape : LocalShiftShape (I := nativeModel) D.base T.f 0 x := Or.inl he
    exact (hshape.critical_iff D.smooth).mp hm
  have hF : {x | T.f x ∈ Icc A.δ (1-A.δ) ∧ IsCriticalPointAt nativeModel T.f x}.Finite :=
    T.critical.subset (fun x hx => hc x hx.1 hx.2)
  obtain ⟨a,b,ha,haP,hQb,hb,hreg,hpair⟩ := b2c_exists_finite_pair_substrip hF
    (fun x hx y hy h => hinj (hc x (Ioo_subset_Icc_self hx.1) hx.2)
      (hc y (Ioo_subset_Icc_self hy.1) hy.2) h)
    (S.property p hpq.1) (S.property q hpq.2.1) hpq.1.2 hpq.2.1.2
    (fun x hx h => hadj x (hc x (Ioo_subset_Icc_self hx) h))
  have hsub : Icc a b ⊆ Icc A.δ (1-A.δ) := Icc_subset_Icc ha.le hb.le
  have hK : IsCompact (T.f ⁻¹' Icc a b) := (Z.compact.union H.compact_band).of_isClosed_subset
    (isClosed_Icc.preimage T.smooth.continuous) (fun x hx => hCover x (hsub hx))
  have hInter (x : W U) (hx : x ∈ T.f ⁻¹' Icc a b) : nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    intro hP
    have he : T.f x = D.base x := by
      by_cases hZ : x ∈ Z.carrier
      · exact T.fixed (H.physical_marked ⟨hP,hZ⟩)
      · exact (state_reference_exterior_germ T hZ).eq_of_nhds
    exact H.physical_off_band x hP (he ▸ hsub hx)
  refine ⟨⟨a,b,ha,hb,⟨haP,hpq.2.2.1.trans hQb⟩,⟨haP.trans hpq.2.2.1,hQb⟩,hK,hInter,?_⟩⟩
  intro x hx hm
  have hxA := (fun h => (hreg x (Or.inl h)) hm : T.f x ≠ a)
  have hxB := (fun h => (hreg x (Or.inr h)) hm : T.f x ≠ b)
  exact hpair x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxA),lt_of_le_of_ne hx.2 hxB⟩ hm

theorem b2s2R3_of_reference_ambient_band [SigmaCompactSpace (W U)] {A : AdmissibleInputR3 D}
    (H : B2CReferenceAmbientBand A) : B2S2R3 A :=
  b2s2R3_of_ambient_pair_bands (ambient_pair_bands_of_reference H)

end Poincare4D.B2S
